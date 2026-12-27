// The crash guard: gets Just Cause 3 past one crash in its own code.
//
// The game goes through a list of game objects. For each one, it checks the
// object's type, reads from it, then calls one of its functions. Another thread
// can destroy the object in between. A destroyed object's table of functions
// is its most basic class's, which has only three, so the call reads the number
// 1.0 that's stored after them as an address and jumps there. The game then
// crashes with "page fault on execute access to 3FF0000000000000".
//
// When an object fails the type check, the game skips it and goes on to the
// next one. This does the same for one that was destroyed after it passed: on
// that exact fault, from that exact call, it carries on at the game's own
// skip. Only the build of Just Cause 3 from July 2016 is guarded. Its code is
// checked byte for byte first, so any other build or program runs as before.
//
// Wine finds out about crashes through signals. This adds its own handler in
// front of Wine's, once Wine's is there, and passes every other signal on to
// Wine's unchanged. The handler can interrupt the game's Windows code, where
// macOS's per-thread storage isn't always set up: just after Wine has handled
// a fault, it isn't. So the handler only reads memory, compares and changes
// registers: nothing that could touch errno, malloc, locks or other per-thread
// storage. Recovering only works under Rosetta, which, unlike an Intel Mac,
// pushes the return address before it faults on the bad address. Bridgeplay
// needs Apple Silicon anyway.
//
// The launcher adds this to the game's process through Bridgeplay, which loads
// STEAM_DYLD_INSERT_LIBRARIES after its own overlay.

#include <dlfcn.h>
#include <mach/mach.h>
#include <mach/mach_vm.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#if defined(__x86_64__)

// Where Wine puts the game's program: it was built without address
// randomization, so always at its preferred address.
#define IMAGE 0x140000000ull

// The game's July 2016 build: when it was built, and the size of its program
// in memory.
#define STAMP 0x5787641cu
#define IMAGE_SIZE 0x3241000u

// The code that's checked, from the start of the type check to the call.
//   mov rax,[rsi+8]; lea rdx,[type]; lea rcx,[rsi+8]; call [rax+0x10]
//   test al,al; je skip
#define CHECK 0x68d4fbu
static const uint8_t check_code[] = {0x48, 0x8b, 0x46, 0x08, 0x48, 0x8d, 0x15, 0x3a, 0xb4, 0x88, 0x02, 0x48, 0x8d,
				     0x4e, 0x08, 0xff, 0x50, 0x10, 0x84, 0xc0, 0x0f, 0x84, 0x0b, 0x03, 0x00, 0x00};
//   mov rax,[rsi+8]; lea rdx,[rsp+0x70]; lea rcx,[rsi+8]; call [rax+0xa8]
#define CALL 0x68d551u
static const uint8_t call_code[] = {0x48, 0x8b, 0x46, 0x08, 0x48, 0x8d, 0x54, 0x24, 0x70, 0x48,
				    0x8d, 0x4e, 0x08, 0xff, 0x90, 0xa8, 0x00, 0x00, 0x00};
// Where the call returns to.
#define RETURN (CALL + sizeof(call_code))
// The slot in the table of functions that the call reads.
#define SLOT 0xa8u
// The game's skip, where the type check jumps for an object of another type:
//   xor r12d,r12d; mov edi,[rbp+0xa8]; mov ebx,[rbp+0xa0]; inc r14d
#define SKIP 0x68d820u
static const uint8_t skip_code[] = {0x45, 0x33, 0xe4, 0x8b, 0xbd, 0xa8, 0x00, 0x00, 0x00,
				    0x8b, 0x9d, 0xa0, 0x00, 0x00, 0x00, 0x41, 0xff, 0xc6};

static const int guarded[] = {SIGSEGV, SIGBUS};
#define GUARDED (sizeof(guarded) / sizeof(guarded[0]))

// Wine's handlers, which every signal that isn't the game's crash goes to.
static struct sigaction wine_action[GUARDED];
static _Atomic bool armed;
static _Atomic unsigned long skipped;

static void guard_handler(int sig, siginfo_t *info, void *context);

// Whether a fault is the game's crash at the guarded call. If it is, the thread
// carries on at the game's skip, as if the call had never been made.
static bool skip_destroyed(siginfo_t *info, void *context)
{
	if (!atomic_load_explicit(&armed, memory_order_acquire) || info == NULL || context == NULL)
		return false;
	_STRUCT_X86_THREAD_STATE64 *state = &((ucontext_t *)context)->uc_mcontext->__ss;
	uint64_t rip = state->__rip, rax = state->__rax, rsp = state->__rsp;
	// The fault was running the code it jumped to, not reading or writing
	// memory: a fault at the start of a real function, such as one that grows
	// the stack, is Wine's to handle.
	if ((uint64_t)info->si_addr != rip)
		return false;
	// rax still holds the object's table, which is in the game's program, so
	// reading from it can't fault. It's where the jump came from.
	if (rax < IMAGE || rax > IMAGE + IMAGE_SIZE - SLOT - sizeof(uint64_t) || rax % sizeof(uint64_t) != 0)
		return false;
	if (*(const uint64_t *)(rax + SLOT) != rip)
		return false;
	// The call that jumped there pushed where it returns to, so the stack is
	// readable.
	if (rsp % 16 != 8 || *(const uint64_t *)rsp != IMAGE + RETURN)
		return false;
	state->__rsp = rsp + sizeof(uint64_t);
	state->__rip = IMAGE + SKIP;
	state->__rax = 0;
	atomic_fetch_add_explicit(&skipped, 1, memory_order_relaxed);
	return true;
}

static void guard_handler(int sig, siginfo_t *info, void *context)
{
	if (skip_destroyed(info, context))
		return;
	for (unsigned i = 0; i < GUARDED; i++)
		if (guarded[i] == sig) {
			wine_action[i].sa_sigaction(sig, info, context);
			return;
		}
}

// Reads the game's memory without faulting if it isn't there.
static bool read_memory(uint64_t address, void *buffer, size_t size)
{
	mach_vm_size_t got = 0;
	return mach_vm_read_overwrite(mach_task_self(), address, size, (mach_vm_address_t)buffer, &got) ==
		       KERN_SUCCESS &&
	       got == size;
}

static bool matches(uint32_t rva, const uint8_t *code, size_t size)
{
	uint8_t found[64];
	return size <= sizeof(found) && read_memory(IMAGE + rva, found, size) && memcmp(found, code, size) == 0;
}

// 1 if the game's July 2016 build is in this process, 0 if no program is there
// yet, and -1 if another program or build is.
static int find_game(void)
{
	uint8_t header[0x200];
	if (!read_memory(IMAGE, header, sizeof(header)))
		return 0;
	uint32_t pe;
	memcpy(&pe, header + 0x3c, sizeof(pe));
	if (header[0] != 'M' || header[1] != 'Z' || pe > sizeof(header) - 0x60 || memcmp(header + pe, "PE\0\0", 4) != 0)
		return -1;
	uint32_t stamp, size;
	memcpy(&stamp, header + pe + 8, sizeof(stamp));
	memcpy(&size, header + pe + 24 + 56, sizeof(size));
	if (stamp != STAMP || size != IMAGE_SIZE)
		return -1;
	if (!matches(CHECK, check_code, sizeof(check_code)) || !matches(CALL, call_code, sizeof(call_code)) ||
	    !matches(SKIP, skip_code, sizeof(skip_code)))
		return -1;
	return 1;
}

// Whether a handler is in Wine's ntdll.so. Wine's handlers don't pass signals
// on, so putting the guard in front of one can't make a loop.
static bool is_wine(void (*handler)(int, siginfo_t *, void *))
{
	Dl_info image;
	if (handler == NULL || dladdr((const void *)handler, &image) == 0 || image.dli_fname == NULL)
		return false;
	const char *slash = strrchr(image.dli_fname, '/');
	return strcmp(slash ? slash + 1 : image.dli_fname, "ntdll.so") == 0;
}

// Puts the guard in front of Wine's handlers, and again if Wine replaces it.
// Returns whether it's in front of both.
static bool take_over(void)
{
	bool all = true;
	for (unsigned i = 0; i < GUARDED; i++) {
		struct sigaction now;
		if (sigaction(guarded[i], NULL, &now) != 0) {
			all = false;
			continue;
		}
		if ((now.sa_flags & SA_SIGINFO) && now.sa_sigaction == guard_handler)
			continue;
		// Only Wine's: until it has one, a crash is the default's, as before,
		// and any other program's handler is left alone.
		if (!(now.sa_flags & SA_SIGINFO) || !is_wine(now.sa_sigaction)) {
			all = false;
			continue;
		}
		wine_action[i] = now;
		struct sigaction ours = now;
		ours.sa_sigaction = guard_handler;
		if (sigaction(guarded[i], &ours, NULL) != 0)
			all = false;
	}
	return all;
}

static void pause_for(double seconds)
{
	struct timespec wait = {(time_t)seconds, (long)((seconds - (time_t)seconds) * 1e9)};
	while (nanosleep(&wait, &wait) != 0)
		;
}

static void *watch(void *unused)
{
	(void)unused;
	// Wine maps the game's program as the process starts. Give up after ten
	// minutes, or at once in a process for another program.
	int found = 0;
	for (int tries = 0; tries < 1200 && found == 0; tries++) {
		pause_for(0.5);
		found = find_game();
	}
	if (found <= 0)
		return NULL;
	// Wine sets its handlers up as it starts too, perhaps after the program
	// is mapped.
	bool ready = false;
	for (int tries = 0; tries < 600 && !(ready = take_over()); tries++)
		pause_for(0.1);
	if (!ready) {
		fprintf(stderr, "justonmac guard: off, Wine's crash handlers weren't found\n");
		return NULL;
	}
	atomic_store_explicit(&armed, true, memory_order_release);
	fprintf(stderr, "justonmac guard: on for Just Cause 3's July 2016 build\n");
	unsigned long told = 0;
	for (;;) {
		pause_for(1.0);
		take_over();
		unsigned long now = atomic_load_explicit(&skipped, memory_order_relaxed);
		if (now != told) {
			fprintf(stderr,
				"justonmac guard: skipped a game object that another thread had destroyed "
				"(%lu so far), instead of crashing\n",
				now);
			told = now;
		}
	}
	return NULL;
}

__attribute__((constructor)) static void guard_load(void)
{
	// The server isn't a Windows program.
	const char *name = getprogname();
	if (name != NULL && strcmp(name, "wineserver") == 0)
		return;
	// No signal is ever for this thread: Wine's handlers expect its own.
	sigset_t all, before;
	sigfillset(&all);
	pthread_sigmask(SIG_SETMASK, &all, &before);
	pthread_t thread;
	pthread_attr_t attr;
	pthread_attr_init(&attr);
	pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
	pthread_create(&thread, &attr, watch, NULL);
	pthread_attr_destroy(&attr);
	pthread_sigmask(SIG_SETMASK, &before, NULL);
}

#endif
