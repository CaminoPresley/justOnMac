#!/usr/bin/python3
"""Tests the crash guard (program/code/guard.m) in Bridgeplay's Wine.

  tools/guard-test.py

It builds a small Windows program that stands in for Just Cause 3: the same
build stamp and size, the same code where the guard looks, and the same bad
call through a table of three functions that the game crashed on. Then it runs
it in a new Wine folder of its own, so the game's own folder and saves are never
touched:

  same build, guard loaded       the guard skips the call: exit code 42
  another build, guard loaded    the guard stays off and Wine reports the crash
  another target, guard loaded   the same call, through another table, to
                                 another bad address is Wine's to report
  another table, guard loaded    the same call, through another table, to the
                                 same address is Wine's to report
  another call, guard loaded     the same call from somewhere else in the
                                 program is Wine's to report
  another crash, guard loaded    the guard passes it on to Wine unchanged
  same build, no guard           Wine reports the crash and the program ends

Wine is set up as the launcher sets up the game's, so a crash ends the program
instead of waiting for an answer to a hidden dialog, and Wine's debugger saves
what it found to a file. Like the game, the stand-in has windows, not a
console, which is why the file is needed. Each run has a minute.

It needs Bridgeplay, Rosetta and Xcode's command line tools, so it isn't part of
tools/check.sh or GitHub Actions.
"""

import os
import struct
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WINE = os.path.expanduser(
    "~/Library/Application Support/bridgeplay/runners/crossover-winecx-11.17/CrossOver/bin"
)

# What the guard checks in the game, from guard.m.
STAMP, SIZE, BASE = 0x5787641C, 0x3241000, 0x140000000
CHECK = 0x68D4FB, bytes.fromhex("48 8b 46 08 48 8d 15 3a b4 88 02 48 8d 4e 08 ff 50 10 84 c0 0f 84 0b 03 00 00")
CALL = 0x68D551, bytes.fromhex("48 8b 46 08 48 8d 54 24 70 48 8d 4e 08 ff 90 a8 00 00 00")
SKIP = 0x68D820, bytes.fromhex("45 33 e4 8b bd a8 00 00 00 8b 9d a0 00 00 00 41 ff c6")
TABLE, TARGET = 0x22FE200, 0x3FF0000000000000
SKIPPED, RETURNED = 42, 1
# As the launcher sets it, in launcher.rs.
DEBUGGER = r"cmd /c winedbg --auto %ld %ld > C:\windows\temp\justonmac-crash.txt 2>&1"
FOUND = os.path.join("drive_c", "windows", "temp", "justonmac-crash.txt")


def program(kind):
    """The stand-in for the game. kind is "crash", "other build", "other target",
    "other table", "other call" or "other crash"."""
    text_rva, rdata_rva = 0x68D000, 0x22FE000
    text = bytearray(b"\xcc" * 0x1000)

    def put(rva, code):
        text[rva - text_rva : rva - text_rva + len(code)] = code

    def jump(at, to):
        return b"\xe9" + struct.pack("<i", to - (at + 5))

    entry, end = 0x68D400, 0x68D900
    # Save the registers the skip changes, and keep the stack as the game's.
    code = bytearray.fromhex("53 55 57 56 41 54 41 56 48 81 ec 88 00 00 00 48 89 e5")
    # Wait a few seconds, so that the guard is on: mov rcx,N; dec rcx; jnz.
    code += b"\x48\xb9" + struct.pack("<Q", 6_000_000_000) + bytes.fromhex("48 ff c9 75 fb")
    if kind == "other crash":
        code += bytes.fromhex("48 8b 04 25 10 00 00 00")  # mov rax,[0x10]
    # rsi is the object; [rsi+8] is its table.
    obj = rdata_rva + 0x300
    code += b"\x48\x8d\x35" + struct.pack("<i", obj - (entry + len(code) + 7))
    # Another copy of the call, which returns somewhere else.
    other_call = 0x68D600
    code += jump(entry + len(code), other_call if kind == "other call" else CALL[0])
    put(entry, code)
    put(other_call, CALL[1])
    after_other = other_call + len(CALL[1])
    put(after_other, bytes.fromhex("b8") + struct.pack("<I", RETURNED) + jump(after_other + 5, end))
    put(*CHECK)
    put(*CALL)
    after_call = CALL[0] + len(CALL[1])
    put(after_call, bytes.fromhex("b8") + struct.pack("<I", RETURNED) + jump(after_call + 5, end))
    put(*SKIP)
    after_skip = SKIP[0] + len(SKIP[1])
    put(after_skip, bytes.fromhex("b8") + struct.pack("<I", SKIPPED) + jump(after_skip + 5, end))
    put(end, bytes.fromhex("48 81 c4 88 00 00 00 41 5e 41 5c 5e 5f 5d 5b c3"))

    # A table of three functions, then 1.0, where the call reads slot 0xa8,
    # as in the game. The object uses it, or another table after it.
    rdata = bytearray(0x1000)
    table = TABLE - rdata_rva
    other = table + 0x200
    for start, target in ((table, TARGET), (other, 0x4000000000000000 if kind == "other target" else TARGET)):
        rdata[start : start + 24] = struct.pack("<QQQ", *[BASE + entry] * 3)
        rdata[start + 0xA8 : start + 0xB0] = struct.pack("<Q", target)
    used = other if kind in ("other target", "other table") else table
    rdata[0x308:0x310] = struct.pack("<Q", BASE + rdata_rva + used)

    # Sections with no data keep the program small but its size the game's.
    sections = [
        (b".bss1", 0x1000, text_rva - 0x1000, None, 0xC0000080),
        (b".text", text_rva, 0x1000, bytes(text), 0x60000020),
        (b".bss2", text_rva + 0x1000, rdata_rva - text_rva - 0x1000, None, 0xC0000080),
        (b".rdata", rdata_rva, 0x1000, bytes(rdata), 0x40000040),
        (b".bss3", rdata_rva + 0x1000, SIZE - rdata_rva - 0x1000, None, 0xC0000080),
    ]
    header = bytearray(0x400)
    header[0:2] = b"MZ"
    struct.pack_into("<I", header, 0x3C, 0x80)
    at = 0x80
    header[at : at + 4] = b"PE\0\0"
    at += 4
    stamp = STAMP + (kind == "other build")
    struct.pack_into("<HHIIIHH", header, at, 0x8664, len(sections), stamp, 0, 0, 0xF0, 0x22)
    at += 20
    struct.pack_into("<HBBIIIII", header, at, 0x20B, 14, 0, 0x1000, 0x1000, 0, entry, text_rva)
    at += 24
    # No address randomization, like the game. Subsystem 2 has windows.
    struct.pack_into(
        "<QIIHHHHHHIIIIHHQQQQII", header, at, BASE, 0x1000, 0x200, 6, 0, 0, 0, 6, 0, 0, SIZE,
        0x400, 0, 2, 0x8100, 0x100000, 0x1000, 0x100000, 0x1000, 0, 16,
    )
    at += 88 + 16 * 8
    raw, body = 0x400, b""
    for name, rva, size, data, flags in sections:
        length = len(data) if data else 0
        struct.pack_into("<8sIIIIIIHHI", header, at, name, size, rva, length, raw if data else 0, 0, 0, 0, 0, flags)
        at += 40
        if data:
            body += data
            raw += length
    return bytes(header) + body


def wine(prefix, *args, guard=None, timeout=60):
    env = {key: value for key, value in os.environ.items() if not key.startswith("DYLD_")}
    env.update(WINEPREFIX=prefix, WINEDEBUG="-all")
    if guard:
        env["DYLD_INSERT_LIBRARIES"] = guard
    try:
        done = subprocess.run(
            [os.path.join(WINE, "wine"), *args], env=env, capture_output=True, text=True,
            errors="replace", timeout=timeout,
        )
        return done.returncode, done.stdout + done.stderr
    except subprocess.TimeoutExpired as late:
        return None, (late.stdout or b"").decode(errors="replace") + (late.stderr or b"").decode(errors="replace")
    finally:
        subprocess.run([os.path.join(WINE, "wineserver"), "-k"], env=env, capture_output=True)


def main():
    if not os.path.exists(os.path.join(WINE, "wine")):
        sys.exit(f"Bridgeplay's Wine isn't at {WINE}")
    with tempfile.TemporaryDirectory(prefix="justonmac-guard-") as work:
        guard = os.path.join(work, "guard.dylib")
        subprocess.run(
            ["/usr/bin/xcrun", "clang", "-O2", "-Wall", "-dynamiclib", "-arch", "x86_64",
             "-mmacosx-version-min=12.0", "-o", guard, os.path.join(ROOT, "program/code/guard.m")],
            check=True,
        )
        prefix = os.path.join(work, "prefix")
        print("Setting up Wine...")
        steps = [("wineboot", "-i")]
        # As the launcher sets up the game's folder.
        steps.append(("reg", "add", r"HKCU\Software\Wine\WineDbg", "/v", "ShowCrashDialog", "/t", "REG_DWORD",
                      "/d", "0", "/f"))
        for key in (r"HKLM\Software\Microsoft\Windows NT\CurrentVersion\AeDebug",
                    r"HKLM\Software\Wow6432Node\Microsoft\Windows NT\CurrentVersion\AeDebug"):
            steps.append(("reg", "add", key, "/v", "Auto", "/t", "REG_SZ", "/d", "1", "/f"))
            steps.append(("reg", "add", key, "/v", "Debugger", "/t", "REG_SZ", "/d", DEBUGGER, "/f"))
        for step in steps:
            code, log = wine(prefix, *step, timeout=300)
            if code != 0:
                sys.exit(f"Setting up Wine failed at {' '.join(step[:2])}, exit code {code}:\n{log[-2000:]}")

        cases = [
            ("same build, guard loaded", "crash", guard, SKIPPED, True),
            ("another build, guard loaded", "other build", guard, None, False),
            ("another target, guard loaded", "other target", guard, None, True),
            ("another table, guard loaded", "other table", guard, None, True),
            ("another call, guard loaded", "other call", guard, None, True),
            ("another crash, guard loaded", "other crash", guard, None, True),
            ("same build, no guard", "crash", None, None, False),
        ]
        failed = 0
        for name, kind, use_guard, wanted, guard_on in cases:
            path = os.path.join(prefix, "drive_c", "standin.exe")
            with open(path, "wb") as out:
                out.write(program(kind))
            found = os.path.join(prefix, FOUND)
            if os.path.exists(found):
                os.remove(found)
            began = time.monotonic()
            code, log = wine(prefix, r"C:\standin.exe", guard=use_guard)
            took = time.monotonic() - began
            crashed = "Unhandled page fault" in log
            on = "justonmac guard: on" in log
            report = open(found, errors="replace").read() if os.path.exists(found) else ""
            # The debugger marks the program that crashed with (D).
            named = any(" (D) " in line and "standin.exe" in line for line in report.splitlines())
            if wanted is not None:
                good = code == wanted and not crashed and not report
            else:
                # Wine reports it, its debugger saves what it found about this
                # program, and the program ends by itself.
                good = code is not None and code != SKIPPED and crashed and "Backtrace:" in report and named
            good = good and on == guard_on
            failed += not good
            ended = "didn't end" if code is None else f"exit code {code}"
            print(f"{'ok  ' if good else 'FAIL'} {name}: {ended} after {took:.0f} s"
                  f"{', crash reported' if crashed else ''}{', guard on' if on else ''}")
            if not good:
                print("\n".join("    " + line for line in log.splitlines() if line.startswith(("wine:", "justonmac"))))
        sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
