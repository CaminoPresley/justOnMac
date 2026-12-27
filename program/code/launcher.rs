//! Starts the game for Steam, faster than Bridgeplay's own script does.
//!
//! Before every start, Steam checks whether the game needs anything installed.
//! Bridgeplay then sets up Wine twice, once for that check and once for the
//! game, even if nothing has changed. After Bridgeplay has started the game
//! successfully, this skips a check that already passed, and runs the same
//! final command that Bridgeplay used. If something that `launch_key` covers
//! has changed, such as Wine, Bridgeplay's settings, the app's links or drive
//! S:, Bridgeplay starts the game instead. The key doesn't cover everything
//! that Bridgeplay repairs, such as Wine's links to fonts, or every graphics
//! file for 32-bit programs.
//!
//! If a start from here ends badly, Bridgeplay does all of its steps next time.
//! Wine's log and the exit code show most crashes. One that leaves no message
//! in the log can look like quitting, because closing Wine hides the exit code.
//! Wine's log is kept after a start that ended badly, as the next one clears it.
//!
//! Steam runs this as a compatibility tool: `run <verb> <program> ...`

use std::collections::BTreeMap;
use std::ffi::{OsStr, OsString, c_int};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{Read, Seek, SeekFrom, Write};
use std::ops::Range;
use std::os::fd::AsRawFd;
use std::os::macos::fs::MetadataExt as _;
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{FileExt, FileTypeExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};
use std::{env, fs, io, thread};

use crate::{GAME_ID, LAUNCHER_TOOL, Paths, Result, bridgeplay_tool, failed, run, write_file};

/// The part of Bridgeplay's script that starts the game. A copy of the script
/// also saves this command. If this ever changes, nothing is saved, so every
/// launch uses Bridgeplay's usual steps.
pub const START: &str = "  env -i HOME=\"$HOME\" USER=\"$USER\" LOGNAME=\"$LOGNAME\" SHELL=\"$SHELL\" \
     TMPDIR=\"$TMPDIR\" \\\n    __CF_USER_TEXT_ENCODING=\"$__CF_USER_TEXT_ENCODING\" \"$@\" \
     >> \"$log\" 2>&1 5>&- &";

/// Leaves out variables such as SteamUser and SteamAppId. They can be private
/// or change each time, so they always come from Steam.
const SAVE: &str = r#"  (umask 077; for item in HOME="$HOME" USER="$USER" LOGNAME="$LOGNAME" \
    SHELL="$SHELL" TMPDIR="$TMPDIR" __CF_USER_TEXT_ENCODING="$__CF_USER_TEXT_ENCODING" "$@"; do
    case "$item" in Steam*=*) ;; *) printf '%s\0' "$item" ;; esac
  done > "$JUSTONMAC_RECORD") || true
"#;

/// The frame pacer, code/pacer.m, which build.rs builds.
const PACER: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/pacer.dylib"));
/// The crash guard, code/guard.m, which build.rs builds too.
const GUARD: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/guard.dylib"));

/// How Bridgeplay's script turns `Auto` off each time it does its usual steps,
/// which a copy of the script changes. See `end_crashed_games`.
pub const ASK_ABOUT_CRASHES: &str = r#"'"Auto"="0"'"#;

/// The names of Wine's own programs, including those of Bridgeplay's servers.
const WINE_PROGRAMS: [&str; 8] = [
    "wine",
    "wine64",
    "wineloader",
    "wine-preloader",
    "wine64-preloader",
    "wineserver",
    "wineserver-arm64",
    "wineserver-x86",
];

/// What Wine runs when a program crashes, written as in Wine's registry files.
/// The debugger's output from a program with windows, such as the game, doesn't
/// reach Wine's log, so it goes to a file: `DEBUGGER_OUTPUT`.
const DEBUGGER: &str =
    r#""cmd /c winedbg --auto %ld %ld > C:\\windows\\temp\\justonmac-crash.txt 2>&1""#;
const DEBUGGER_OUTPUT: &str = "pfx/drive_c/windows/temp/justonmac-crash.txt";

/// One of Wine's registry keys, and the values it needs. Both are written as in
/// Wine's registry files.
type RegistryKey = (&'static str, &'static [(&'static str, &'static str)]);

const AE_DEBUG: &[(&str, &str)] = &[("Auto", r#""1""#), ("Debugger", DEBUGGER)];

/// Each of Wine's registry files that `end_crashed_games` changes.
const CRASH_SETTINGS: [(&str, &[RegistryKey]); 2] = [
    (
        "system.reg",
        &[
            (
                r"Software\\Microsoft\\Windows NT\\CurrentVersion\\AeDebug",
                AE_DEBUG,
            ),
            (
                r"Software\\Wow6432Node\\Microsoft\\Windows NT\\CurrentVersion\\AeDebug",
                AE_DEBUG,
            ),
        ],
    ),
    (
        "user.reg",
        &[(
            r"Software\\Wine\\WineDbg",
            &[("ShowCrashDialog", "dword:00000000")],
        )],
    ),
];

/// How many of Wine's logs from starts that ended badly are kept.
const CRASH_LOGS: usize = 10;

static STOP: AtomicBool = AtomicBool::new(false);

extern "C" fn stop_requested(_: c_int) {
    STOP.store(true, Ordering::Relaxed);
}

unsafe extern "C" {
    fn signal(signal: c_int, handler: extern "C" fn(c_int)) -> usize;
    fn kill(pid: c_int, signal: c_int) -> c_int;
    fn sysctl(
        name: *const c_int,
        length: u32,
        old: *mut u8,
        old_length: *mut usize,
        new: *const u8,
        new_length: usize,
    ) -> c_int;
    fn getuid() -> u32;
    fn fcntl(file: c_int, command: c_int, ...) -> c_int;
}

/// macOS's `struct flock`.
#[repr(C)]
struct FileLock {
    start: i64,
    length: i64,
    pid: c_int,
    kind: i16,
    whence: i16,
}

const SIGHUP: c_int = 1;
const SIGINT: c_int = 2;
const SIGKILL: c_int = 9;
const SIGTERM: c_int = 15;

/// How many seconds Bridgeplay's Wine stays open after its last program.
const WINE_STAYS_OPEN: u64 = 30;
/// How many seconds the program that `start_wine_early` runs stays open.
const EARLY_PROGRAM: u64 = 10;

/// Like Bridgeplay, a game that ends sooner than this may not have worked.
const SHORT_GAME: Duration = Duration::from_secs(60);

/// The parts of Wine that Bridgeplay checks before every launch. Without one
/// of them, Wine didn't finish setting up its files.
const CORE_DLLS: [&str; 7] = [
    "kernel32", "mspatcha", "ucrtbase", "user32", "version", "win32u", "ws2_32",
];

/// Microsoft's C++ runtime. Bridgeplay tells Wine to use each one that isn't
/// Wine's own.
const CPP_RUNTIMES: [&str; 11] = [
    "concrt140",
    "msvcp140",
    "msvcp140_1",
    "msvcp140_2",
    "msvcp140_atomic_wait",
    "msvcp140_codecvt_ids",
    "vcamp140",
    "vccorlib140",
    "vcomp140",
    "vcruntime140",
    "vcruntime140_1",
];

/// Returns this tool's folder if Steam is running this program as the tool.
pub fn tool_folder(exe: &Path) -> Option<PathBuf> {
    let folder = exe.parent()?;
    (exe.ends_with("run") && folder.ends_with(LAUNCHER_TOOL)).then(|| folder.to_path_buf())
}

/// Does what Steam asked, and returns the exit code to give it.
pub fn main(tool: &Path) -> Result<i32> {
    let paths = Paths::for_this_mac()?;
    let bridgeplay = bridgeplay_tool(&paths).ok_or("Bridgeplay's tool was not found.")?;
    let home = env::home_dir().ok_or("Your home folder could not be found.")?;
    let launch = Launch {
        tool: tool.to_path_buf(),
        bridgeplay: paths
            .steam_dir
            .join("compatibilitytools.d")
            .join(bridgeplay),
        bridgeplay_data: paths.bridgeplay_data,
        wine_servers: format!("/tmp/.wine-{}", user_id()).into(),
        crash_logs: home.join("Library/Logs/justOnMac"),
        waits: Waits::default(),
        args: env::args_os().skip(1).collect(),
        env: env::vars_os().collect(),
    };
    launch.with_frame_pacer().with_crash_guard().run()
}

pub struct Launch {
    pub tool: PathBuf,
    /// The Bridgeplay tool that this one stands in for.
    pub bridgeplay: PathBuf,
    pub bridgeplay_data: PathBuf,
    /// Where Wine keeps a folder for each of this user's running servers.
    pub wine_servers: PathBuf,
    /// Where Wine's logs from starts that ended badly are kept.
    pub crash_logs: PathBuf,
    pub waits: Waits,
    /// The verb, then the program to run.
    pub args: Vec<OsString>,
    pub env: BTreeMap<OsString, OsString>,
}

/// How long the launcher waits before it closes programs that are stuck.
pub struct Waits {
    /// How long a crashed game can stay open after Wine's debugger names it.
    /// Wine usually closes it straight after that.
    pub crashed: Duration,
    /// How long Bridgeplay's script can take to close Wine.
    pub closing: Duration,
}

impl Default for Waits {
    fn default() -> Self {
        Self {
            crashed: Duration::from_secs(20),
            closing: Duration::from_secs(15),
        }
    }
}

/// A Bridgeplay setting, and whether a value is one Bridgeplay's per-game
/// files accept for it.
type Setting = (&'static str, fn(&str) -> bool);

/// The settings that choose a frame limit, or turn it off.
const FRAME_LIMITS: [Setting; 2] = [("FPS_LIMIT", is_frame_limit), ("FPS_LIMIT_OFF", is_switch)];

/// The other settings that affect how this limits frames.
const FRAME_GENERATION: Setting = ("FRAMEGEN", is_frame_generation_setting);
const SUSTAINED: Setting = ("SUSTAINED", is_switch);

/// What Bridgeplay's settings files choose, from reading each of them once.
#[derive(Default)]
struct FileSettings {
    /// The value Bridgeplay's per-game files give each setting.
    fixes: BTreeMap<&'static str, String>,
    /// Whether a pick in Bridgeplay's in-game sidebar sets a frame limit.
    sidebar_limit: bool,
}

/// The final command Bridgeplay used to start the game.
#[derive(Debug, PartialEq)]
pub struct Recorded {
    pub env: Vec<(OsString, OsString)>,
    pub command: Vec<OsString>,
}

/// Whether Wine is running for the game's Wine files.
enum Wine {
    Closed,
    /// The server's socket: its disk, place on it and creation time. Each new
    /// server makes its own.
    Open(String),
    /// It's starting or closing, or its details can't be read.
    Unknown,
}

impl Launch {
    /// Left alone, the game draws frames faster than the display can show them,
    /// and each extra frame costs as much CPU as one that's shown. On High, the
    /// game drew about 220 FPS on a 120 Hz display. Holding it to the display's
    /// refresh rate cut its CPU use in the opening by about 40%.
    ///
    /// Bridgeplay's own frame limit can do that too, but it lets finished
    /// frames queue for the screen. justOnMac's frame pacer times each frame
    /// for the refresh it's meant for, so frames reach the screen much sooner.
    /// The queue also hid late frames, so a few more of them show. After one,
    /// the pacer starts frames about two refreshes ahead at 120 Hz for a few
    /// seconds, to hide the next. The release notes have the measurements, which
    /// are all from a 120 Hz display.
    ///
    /// The pacer keeps display sync on, so the picture doesn't tear, and it's
    /// used whatever the user chose for Bridgeplay's VSync.
    ///
    /// This keeps any frame limit the user chose for Bridgeplay, including
    /// turning the limit off. To use Bridgeplay's limit as v0.4.1 did, the
    /// launch options need `BRIDGEPLAY_FPS_LIMIT=display` and
    /// `BRIDGEPLAY_FPS_LIMIT_OFF=0`, as a saved `FPS_LIMIT_OFF=1` would still
    /// turn it off. A sidebar pick that Steam hasn't moved to the launch options
    /// yet wins over both. Bridgeplay's limit is used instead of the pacer
    /// with frame generation or sustained performance, or if the pacer can't
    /// be saved. If the user turns on a limit in Bridgeplay's sidebar while
    /// playing, the pacer stands down.
    pub fn with_frame_pacer(mut self) -> Self {
        if !self.starts_this_game() {
            return self;
        }
        let files = self.file_settings();
        if self.user_chose_limit(&files) {
            return self;
        }
        // Frame generation makes its own frames between the game's.
        let frame_generation = self
            .chosen_value(FRAME_GENERATION, &files)
            .is_some_and(|value| !is_off(&value));
        // Sustained performance lowers Bridgeplay's limit while the Mac runs
        // hot, even if no limit is set. Only exactly 1 turns it on.
        let sustained = self
            .chosen_value(SUSTAINED, &files)
            .is_some_and(|value| value == "1");
        let pacer = (!frame_generation && !sustained)
            .then(|| self.save_library("pacer.dylib", PACER))
            .flatten();
        let Some(pacer) = pacer else {
            self.env
                .insert("BRIDGEPLAY_FPS_LIMIT".into(), "display".into());
            return self;
        };
        self.add_library(pacer);
        self
    }

    /// Adds the crash guard to the game's process. It gets the game past one
    /// known crash, and has nothing to do with how frames are limited, so it's
    /// used with any settings. Without it, the game still runs.
    pub fn with_crash_guard(mut self) -> Self {
        if self.starts_this_game()
            && let Some(guard) = self.save_library("guard.dylib", GUARD)
        {
            self.add_library(guard);
        }
        self
    }

    /// Bridgeplay loads these after its own overlay, in the game's process.
    fn add_library(&mut self, library: PathBuf) {
        let name = OsString::from("STEAM_DYLD_INSERT_LIBRARIES");
        let mut libraries = self.env.remove(&name).unwrap_or_default();
        if !libraries.is_empty() {
            libraries.push(":");
        }
        libraries.push(library);
        self.env.insert(name, libraries);
    }

    /// Saves a library next to this program, if it isn't there already. A new
    /// file replaces the old one, so a game that's using it is fine.
    fn save_library(&self, name: &str, data: &[u8]) -> Option<PathBuf> {
        let path = self.tool.join(name);
        if fs::read(&path).is_ok_and(|saved| saved == data) {
            return Some(path);
        }
        let partial = self.tool.join(format!("{name}.{}", std::process::id()));
        let saved = fs::write(&partial, data).and_then(|()| fs::rename(&partial, &path));
        if saved.is_err() {
            let _ = fs::remove_file(&partial);
            return None;
        }
        Some(path)
    }

    fn starts_this_game(&self) -> bool {
        let verb = self.args.first();
        self.is_this_game() && verb.is_some_and(|verb| verb == "waitforexitandrun")
    }

    fn is_this_game(&self) -> bool {
        self.var("STEAM_COMPAT_APP_ID") == Some(OsStr::new(GAME_ID))
    }

    /// Whether the user chose a frame limit, or turned it off, in Steam's
    /// launch options, with the BRIDGEPLAY_ or NOTPROTON_ prefix, or in
    /// Bridgeplay's settings files in a way that Bridgeplay accepts.
    fn user_chose_limit(&self, files: &FileSettings) -> bool {
        files.sidebar_limit
            || FRAME_LIMITS.iter().any(|&(setting, _)| {
                files.fixes.contains_key(setting) || self.launch_option(setting).is_some()
            })
    }

    /// The value Bridgeplay uses for `setting`: a launch option, then its
    /// per-game files.
    fn chosen_value(&self, (setting, _): Setting, files: &FileSettings) -> Option<String> {
        self.launch_option(setting)
            .map(|value| value.to_string_lossy().into_owned())
            .or_else(|| files.fixes.get(setting).cloned())
    }

    /// The launch option for `setting`, NOTPROTON_ before BRIDGEPLAY_. As in
    /// Bridgeplay, one that's set but empty still wins over the ones after it.
    fn launch_option(&self, setting: &str) -> Option<&OsString> {
        ["NOTPROTON_", "BRIDGEPLAY_"]
            .iter()
            .find_map(|prefix| self.env.get(OsStr::new(&format!("{prefix}{setting}"))))
    }

    /// Bridgeplay's per-game files, in the order it reads them.
    fn fix_files(&self) -> [PathBuf; 4] {
        [
            ("gamefixes-default", "default"),
            ("gamefixes", "default"),
            ("gamefixes-default", GAME_ID),
            ("gamefixes", GAME_ID),
        ]
        .map(|(folder, name)| {
            self.bridgeplay_data
                .join(folder)
                .join(format!("{name}.conf"))
        })
    }

    /// Where Bridgeplay's in-game sidebar saves a pick, until Steam moves it to
    /// the launch options.
    fn sidebar_file(&self) -> PathBuf {
        self.bridgeplay_data
            .join(format!("quick-settings/{GAME_ID}.conf"))
    }

    /// Reads each of Bridgeplay's settings files once.
    fn file_settings(&self) -> FileSettings {
        let mut settings = FileSettings::default();
        // The last value Bridgeplay accepts wins. It ignores files over 64 KiB.
        for path in self.fix_files() {
            read_settings(&path, 65536, |line| {
                let Some((key, value)) = fix_setting(line) else {
                    return;
                };
                for (setting, valid) in FRAME_LIMITS
                    .into_iter()
                    .chain([FRAME_GENERATION, SUSTAINED])
                {
                    if key == setting && valid(value) {
                        settings.fixes.insert(setting, value.to_string());
                    }
                }
            });
        }
        // Bridgeplay applies this at the next start. It only takes the
        // BRIDGEPLAY_ names here, and ignores links and files over 4 KiB.
        let sidebar = self.sidebar_file();
        if !sidebar.is_symlink() {
            read_settings(&sidebar, 4096, |line| {
                let pick = line
                    .strip_prefix("BRIDGEPLAY_")
                    .and_then(|line| line.split_once('='));
                settings.sidebar_limit |= pick.is_some_and(|(key, value)| {
                    FRAME_LIMITS
                        .iter()
                        .any(|(setting, valid)| key == *setting && valid(value))
                });
            });
        }
        settings
    }

    /// Turns off the game's own VSync once, the first time the game has saved
    /// its settings. This matters if the user turns the frame limit off: with
    /// VSync on, any frame that misses the display's refresh then waits for the
    /// next one, so busy scenes drop towards half the refresh rate. The pacer
    /// and Bridgeplay's limit keep display sync on either way. If the user
    /// turns the game's VSync back on in its options, it stays on.
    pub fn turn_off_game_vsync(&self) {
        let done = self.tool.join("game-vsync-off");
        let settings = self.data().join(
            "pfx/drive_c/users/steamuser/Documents/Square Enix/Just Cause 3/Saves/0/settings.json",
        );
        if done.exists() {
            return;
        }
        // The game hasn't saved its settings yet, so try again next time.
        let Ok(mut text) = fs::read_to_string(&settings) else {
            return;
        };
        let Some(at) = vsync_value(&text) else {
            return;
        };
        if text.as_bytes()[at] == b'1' {
            text.replace_range(at..at + 1, "0");
            if replace_file(&settings, text.as_bytes()).is_err() {
                return;
            }
        }
        let _ = write_file(&done, "");
    }

    /// Makes a crashed game end by itself. Bridgeplay turns off the setting
    /// that does this, so Wine asks first whether to look for the cause. That
    /// message is behind the full-screen game, which looks frozen until someone
    /// closes it, and nothing shows that it crashed. With these settings, Wine's
    /// debugger saves the cause, then ends the game.
    ///
    /// Wine reads these files when it starts, and replaces them when it closes,
    /// so they're only changed while it's closed. None of the files that decide
    /// whether the saved command can be used are changed, so the game starts as
    /// quickly as before. Bridgeplay's own steps change the setting back while
    /// Wine is open, so `copy_bridgeplay` changes that too.
    fn end_crashed_games(&self) {
        let is_closed = || matches!(self.wine_server(), Wine::Closed);
        // Unfinished Wine files are for Bridgeplay to repair first.
        if !is_closed() || self.bridgeplay_has_work() {
            return;
        }
        let Some(lock) = self.lock_prefix() else {
            return;
        };
        for (name, keys) in CRASH_SETTINGS {
            let path = self.data().join("pfx").join(name);
            let Ok(mut file) = fs::read(&path) else {
                continue;
            };
            if !file.starts_with(b"WINE REGISTRY Version 2\n") {
                continue;
            }
            let mut changed = false;
            for (key, values) in keys {
                changed |= set_registry_values(&mut file, key, values, SystemTime::now());
            }
            // Another program could have started Wine since.
            if changed && is_closed() {
                match replace_file(&path, &file) {
                    Ok(()) => self.log(&format!("changed crash settings in {name}")),
                    Err(error) => self.log(&format!("couldn't change {name}: {error}")),
                }
            }
        }
        // The start takes this lock again straight away. Only closing the file
        // could leave it locked, while another program is starting with a copy.
        let _ = lock.unlock();
    }

    pub fn run(&self) -> Result<i32> {
        let verb = self.args.first().map(|verb| verb.as_bytes());
        self.wait_for_wine_to_close();
        let is_game = self.is_this_game() && self.var("STEAM_COMPAT_DATA_PATH").is_some();
        match verb {
            // The check can leave Wine open for the game, so it needs the crash
            // settings too.
            Some(b"run") if is_game && self.is_install_check() => {
                self.end_crashed_games();
                self.check_installs()
            }
            Some(b"waitforexitandrun") if is_game => {
                self.end_crashed_games();
                self.start()
            }
            _ => {
                // This replaces this program, so it only returns if it fails.
                let error = self.bridgeplay_command(&self.bridgeplay).exec();
                Err(failed("run", &self.bridgeplay, error))
            }
        }
    }

    fn var(&self, name: &str) -> Option<&OsStr> {
        self.env
            .get(OsStr::new(name))
            .map(OsString::as_os_str)
            .filter(|value| !value.is_empty())
    }

    fn data(&self) -> PathBuf {
        self.var("STEAM_COMPAT_DATA_PATH")
            .unwrap_or_default()
            .into()
    }

    fn is_install_check(&self) -> bool {
        self.args
            .get(1)
            .is_some_and(|program| Path::new(program).ends_with("iscriptevaluator.exe"))
    }

    fn bridgeplay_command(&self, folder: &Path) -> Command {
        let mut command = Command::new(folder.join("run"));
        command.args(&self.args).env_clear().envs(&self.env);
        command
    }

    /// Skips the install check if it has already passed and nothing it
    /// depends on has changed since.
    fn check_installs(&self) -> Result<i32> {
        let saved = self.tool.join("install-check");
        let key = self.install_key();
        // The check can install these itself, so they're added after it.
        let with_runtimes = |key: &String| format!("{key}\n{}", self.cpp_runtimes());
        if key.is_some() && fs::read_to_string(&saved).ok() == key.as_ref().map(with_runtimes) {
            self.log("skipped install check");
            self.start_wine_early();
            return Ok(0);
        }
        let _ = fs::remove_file(&saved);
        let folder = self.check_folder();
        let status = self
            .bridgeplay_command(&folder)
            .status()
            .map_err(|error| failed("run", &folder, error))?;
        if let Some(key) = key
            && status.success()
        {
            let _ = write_file(&saved, &with_runtimes(&key));
        }
        Ok(exit_code(status))
    }

    /// The tool to run the install check with. Bridgeplay skips steps that its
    /// last run already did, but only if that run used the same script. The
    /// game uses the copy, so the check does too. Bridgeplay also shares a
    /// template for new Wine files between games, and makes it again if the
    /// script is different, so its own script sets those up.
    fn check_folder(&self) -> PathBuf {
        (!self.bridgeplay_has_work())
            .then(|| self.copy_bridgeplay())
            .flatten()
            .unwrap_or_else(|| self.bridgeplay.clone())
    }

    /// Steam waits about a second before it starts the game. This starts Wine
    /// during that time. If Steam doesn't start the game, Wine closes by
    /// itself. If a file has changed, Bridgeplay will start the game, and
    /// would have to close this Wine first, so this doesn't start it. Steam's
    /// settings for the game aren't known yet. If those have changed,
    /// Bridgeplay closes it.
    fn start_wine_early(&self) {
        if self.bridgeplay_has_work() || !self.last_launch_ended_well() {
            return;
        }
        let Some(_lock) = self.lock_prefix() else {
            return;
        };
        let saved = fs::read(self.tool.join("launch")).unwrap_or_default();
        let Some(recorded) = after_key(&saved).and_then(parse) else {
            return;
        };
        let value = |name: &str| {
            let found = recorded.env.iter().find(|(key, _)| key == name);
            found.map(|(_, value)| PathBuf::from(value))
        };
        let (Some(wine), Some(server)) = (value("CX_ROOT"), value("WINESERVER")) else {
            return;
        };
        if value("WINEPREFIX") != Some(self.data().join("pfx")) {
            return;
        }
        let game = recorded.command.iter().find(|arg| is_game(arg));
        let files = game.and_then(|game| self.files_key(Path::new(game)));
        if !files.is_some_and(|files| saved.starts_with(files.as_bytes())) {
            return;
        }
        if !self.wine_is_ready() {
            return;
        }
        let wine = wine.join("lib/wine/x86_64-unix/wine");
        let command = |program: &Path| {
            let mut command = Command::new(program);
            command
                .env_clear()
                .envs(recorded.env.iter().map(|(name, value)| (name, value)))
                .env("WINELOADER", &wine)
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                // Steam mustn't treat this as part of the check.
                .process_group(0);
            command
        };
        // Wine stays ready for 30 seconds after its last program closes. Its
        // own services only stay open while another program is, so wait for
        // about 10 seconds. This fails if Wine is already open.
        let started = command(&server)
            .arg(format!("-p{WINE_STAYS_OPEN}"))
            .status()
            .is_ok_and(|status| status.success());
        if !started {
            return;
        }
        // The game only uses this Wine if it can tell that it's this one.
        if let Wine::Open(socket) = self.wine_server() {
            let note = format!("{socket}\n{}\n", seconds_now());
            let _ = write_file(&self.early_note(), &note);
        }
        let wait = format!("ping -n {} 127.0.0.1 >nul", EARLY_PROGRAM + 1);
        let _ = command(&wine).args(["cmd.exe", "/c", &wait]).spawn();
    }

    /// Steam's list of what to install, and the Wine files it's installed in.
    /// `None` if the list can't be read, so the check always runs.
    fn install_key(&self) -> Option<String> {
        if self.wants_full_launch() || self.bridgeplay_has_work() {
            return None;
        }
        let client = self.var("STEAM_COMPAT_CLIENT_INSTALL_PATH")?;
        // The list's path uses Windows separators.
        let list = self.args.get(2)?.to_str()?.replace('\\', "/");
        let list = fs::read_to_string(Path::new(client).join(list)).ok()?;
        let pfx = self.data().join("pfx");
        // Wine's saved settings change as it runs, so only check that they're
        // in the same place.
        Some(format!(
            "{}\n{}\n{}{}{}{list}",
            env!("CARGO_PKG_VERSION"),
            folder_id(&pfx)?,
            file_id(&self.bridgeplay.join("run")),
            file_id(&self.bridgeplay.join("build")),
            file_id(Path::new(self.args.get(1)?)),
        ))
    }

    fn start(&self) -> Result<i32> {
        listen_for_stop();
        let _ = fs::remove_file(self.debugger_output());
        self.turn_off_game_vsync();
        let saved = self.tool.join("launch");
        if let Some(status) = self.start_from_saved(&saved)? {
            return Ok(status);
        }
        let _ = fs::remove_file(&saved);
        self.start_with_bridgeplay(&saved)
    }

    /// Starts the game with the saved command. Returns `None` if Bridgeplay
    /// has to start it instead, because something has changed, or because it
    /// isn't certain that this is safe.
    fn start_from_saved(&self, saved: &Path) -> Result<Option<i32>> {
        let Ok(data) = fs::read(saved) else {
            return Ok(None);
        };
        // Nothing else can change the Wine files between checking them and
        // starting the game. Bridgeplay takes this lock itself, so it has to
        // be released before Bridgeplay runs.
        let Some(lock) = self.lock_prefix() else {
            self.log("full start, the Wine files are locked");
            return Ok(None);
        };
        let Some(recorded) = self.matching(&data) else {
            return Ok(None);
        };
        if !self.wine_is_ready() {
            self.log("full start, Wine is in use");
            return Ok(None);
        }
        let began = SystemTime::now();
        let ended = self.start_directly(&recorded, lock)?;
        // Unless the game drew something and ended well, let Bridgeplay start
        // it next time. A game that crashes can still exit with 0.
        let worked = ended.is_some_and(|(_, ended_well)| ended_well)
            && self.drew_since(began)
            && !shows_crash(&self.wine_log());
        if !worked {
            let _ = fs::remove_file(saved);
            let _ = fs::remove_file(self.tool.join("install-check"));
            // Bridgeplay doesn't know about this start, so its record can still
            // say that the last one went well, and it would skip steps. Without
            // a record, it does all of them, and then saves a new one.
            let _ = fs::remove_file(self.last_launch());
        }
        Ok(ended.map(|(code, _)| code))
    }

    /// Returns the saved command if nothing it depends on has changed. The
    /// file is the key, two NULs, then the command.
    pub fn matching(&self, data: &[u8]) -> Option<Recorded> {
        let command = after_key(data)?;
        let key = &data[..data.len() - command.len() - 2];
        let same = key == self.launch_key()?.as_bytes();
        let recorded = same.then(|| parse(command)).flatten()?;
        let prefix = self.data().join("pfx");
        let ours = recorded
            .env
            .iter()
            .any(|(name, value)| name == "WINEPREFIX" && Path::new(value) == prefix);
        (ours && self.last_launch_ended_well()).then_some(recorded)
    }

    /// Everything that Bridgeplay's final command depends on. Returns `None`
    /// if Bridgeplay has work waiting, such as repairing the Wine files.
    pub fn launch_key(&self) -> Option<String> {
        if self.wants_full_launch() || self.bridgeplay_has_work() {
            return None;
        }
        let mut key = self.files_key(Path::new(self.args.get(1)?))?;
        key += &format!("{:?}\n{:?}\n", self.args, env::current_dir().ok()?);
        for (name, value) in &self.env {
            if affects_launch(name) {
                key += &format!("{name:?}={value:?}\n");
            }
        }
        Some(key)
    }

    /// The start of the launch key: every file that Bridgeplay's final command
    /// depends on. The rest of the key comes from Steam when it starts `game`.
    fn files_key(&self, game: &Path) -> Option<String> {
        let data = self.data();
        let support = &self.bridgeplay_data;
        let build = fs::read_to_string(self.bridgeplay.join("build")).ok()?;
        let engine = support.join(format!("runners/crossover-{}/CrossOver", build.trim()));
        let wine = engine.join("lib/wine");
        let backends = engine.join("lib/notproton-backends");
        let external = engine.join("lib/external");
        let bundle = support.join(format!("launchers/{GAME_ID}/Just Cause 3.app"));
        let app = bundle.join("Contents");
        let system = data.join("pfx/drive_c/windows/system32");
        let mut files = vec![
            PathBuf::from("/System/Library/CoreServices/SystemVersion.plist"),
            self.bridgeplay.join("run"),
            self.bridgeplay.join("build"),
            self.bridgeplay.join("flavor"),
            support.join("overlay-shim.dylib"),
            support.join("gamecontrollerdb.txt"),
            support.join("gamecontrollerdb.merged.txt"),
            support.join("release-xinput-usb"),
            app.join("Info.plist"),
            app.join("MacOS/launcher"),
            app.join("MacOS/wine"),
            engine.join(".notproton-msync"),
            engine.join("bin/wineserver"),
            external.join("libd3dshared.dylib"),
            external.join("D3DMetal.framework/D3DMetal"),
            // The app links to what's in these folders, so adding or removing
            // a file matters.
            wine.clone(),
            wine.join("x86_64-unix"),
            wine.join("x86_64-unix/wine"),
            wine.join("x86_64-unix/ntdll.so"),
            // Wine updates its files if this is from another version.
            data.join("pfx/.update-timestamp"),
            data.join("notproton-build"),
            data.join("notproton-msync"),
            data.join("notproton-game-drive"),
            data.join("notproton-hidden-controllers"),
            // An install check doesn't get the game's launch options, so it
            // can undo the setting that this stands for, and then deletes it.
            data.join("notproton-disable-hidraw"),
        ];
        for dll in [
            "ntdll",
            "d3d10",
            "d3d10core",
            "d3d11",
            "d3d12",
            "dxgi",
            "winemetal",
            "nvapi",
            "nvapi64",
            "version",
        ] {
            files.push(system.join(dll).with_extension("dll"));
        }
        // Bridgeplay puts these back if they're missing or different.
        for dll in ["lsteamclient", "Steam", "winemetal"] {
            files.push(
                system
                    .with_file_name("syswow64")
                    .join(dll)
                    .with_extension("dll"),
            );
        }
        // Only Bridgeplay's own steps read these. The sidebar's can hold a frame
        // limit or other pick that Steam hasn't moved to the launch options yet.
        files.extend(self.fix_files());
        files.push(self.sidebar_file());
        let mut inside: Vec<_> = fs::read_dir(data.join("pfx/drive_c/Program Files (x86)/Steam"))
            .ok()?
            .filter_map(|file| Some(file.ok()?.path()))
            .filter(|path| path.is_file())
            .collect();
        inside.sort();
        files.extend(inside);

        // What Bridgeplay copies into the Wine files, from its Steam bridge
        // and from Wine itself. Updating it in place changes nothing else.
        files.push(engine.join("share/wine/wine.inf"));
        files.push(wine.join("x86_64-unix/lsteamclient.so"));
        for folder in ["x86_64-windows", "i386-windows"] {
            for dll in [
                "ntdll",
                "lsteamclient",
                "d3d10",
                "d3d10core",
                "d3d11",
                "d3d12",
                "dxgi",
                "winemetal",
                "nvapi",
                "nvapi64",
                "nvngx",
                "version",
            ] {
                files.push(wine.join(folder).join(dll).with_extension("dll"));
            }
        }
        add_files_inside(&support.join("bridge"), &mut files).ok()?;
        // DXMT, DXVK and the other graphics. An older engine has none.
        if backends.exists() {
            add_files_inside(&backends, &mut files).ok()?;
        }

        let mut key = format!("{}\n{}\n", env!("CARGO_PKG_VERSION"), env::consts::ARCH);
        key += &folder_id(&data.join("pfx"))?;
        // Adding or removing a file here, such as a mod, changes its folder.
        key += &file_id(game.parent()?);
        key += &file_id(game);
        for file in files {
            key += &file_id(&file);
        }
        // The app has to use the same file as Wine does, or the game loads two
        // copies of it. A new file with the same contents isn't the same file.
        let is_linked = is_same_file(
            &app.join("MacOS/ntdll.so"),
            &wine.join("x86_64-unix/ntdll.so"),
        );
        key += &format!("ntdll.so linked: {is_linked}\n{}\n", self.cpp_runtimes());
        // Bridgeplay puts back any of the app's links that are missing or lead
        // elsewhere.
        let mut in_app = Vec::new();
        if bundle.exists() {
            add_files_inside(&bundle, &mut in_app).ok()?;
        }
        for path in in_app {
            if let Ok(target) = fs::read_link(&path) {
                key += &format!("{path:?} {target:?}\n");
            }
        }
        // Bridgeplay's note of where drive S: leads doesn't show whether it
        // still does. The library's own files change too often to include.
        let drive = fs::read_link(data.join("pfx/dosdevices/s:"));
        key += &format!("S: {:?}\n", drive.map_err(|error| error.kind()));
        // Bridgeplay only reads the first line, the graphics it uses. The
        // second says why it chose them, and each install check changes it.
        let backend = data.join("notproton-backend");
        let graphics = fs::read_to_string(&backend).ok();
        let graphics = graphics.as_deref().and_then(|text| text.lines().next());
        key += &format!("{backend:?} {graphics:?}\n");
        Some(key)
    }

    /// Whether Bridgeplay has work waiting, such as repairing the Wine files.
    fn bridgeplay_has_work(&self) -> bool {
        let data = self.data();
        let pfx = data.join("pfx");
        let Ok(mut files) = fs::read_dir(&data) else {
            return true;
        };
        // Bridgeplay was interrupted while it replaced or set up the Wine
        // files, or while it moved the user's folders inside them.
        let was_interrupted = files.any(|file| {
            file.map_or(true, |file| {
                let name = file.file_name();
                let name = name.as_bytes();
                name.starts_with(b"pfx.replaced.") || name.starts_with(b"pfx.seeding.")
            })
        });
        was_interrupted
            || [
                data.join("notproton-switch"),
                data.join("notproton-rebuild"),
                pfx.join("drive_c/users/.notproton-fold-moving"),
            ]
            .iter()
            .any(|waiting| fs::symlink_metadata(waiting).is_ok())
            || !has_core_files(&pfx)
            || !has_profile(&pfx)
    }

    /// Where Bridgeplay saves how its last launch of the game ended.
    fn last_launch(&self) -> PathBuf {
        self.data().join("bridgeplay-last-launch")
    }

    /// Whether Bridgeplay's last launch of the game ended in one of the ways
    /// that lets Bridgeplay skip steps in the next one. If it crashed, or
    /// nothing was saved about it, Bridgeplay does all of them.
    fn last_launch_ended_well(&self) -> bool {
        let last = fs::read_to_string(self.last_launch()).unwrap_or_default();
        let code = last.lines().find_map(|line| line.strip_prefix("code="));
        matches!(code, Some("ok" | "quit_early" | "stopped_from_steam"))
    }

    /// Whether each part of Microsoft's C++ runtime is missing, Wine's own, or
    /// Microsoft's, decided as Bridgeplay does. An install check can replace
    /// Wine's own.
    fn cpp_runtimes(&self) -> String {
        let system = self.data().join("pfx/drive_c/windows/system32");
        let kind = |name: &str| {
            let path = system.join(name).with_extension("dll");
            if !path.is_file() {
                return "missing";
            }
            let mut mark = [0; 16];
            let read = fs::File::open(path).and_then(|dll| dll.read_exact_at(&mut mark, 64));
            if read.is_ok() && &mark == b"Wine builtin DLL" {
                "wine"
            } else {
                "native"
            }
        };
        CPP_RUNTIMES
            .map(|name| format!("{name}={}", kind(name)))
            .join(" ")
    }

    /// Bridgeplay's setting that runs all of its steps on every launch.
    fn wants_full_launch(&self) -> bool {
        let set = |name: &str| self.var(name) == Some(OsStr::new("1"));
        set("BRIDGEPLAY_FULL_LAUNCH") || set("NOTPROTON_FULL_LAUNCH")
    }

    /// Runs the command Bridgeplay last used, with Steam's current details.
    /// Returns the exit code, and whether the game ended well. `None` if it
    /// couldn't start.
    fn start_directly(&self, recorded: &Recorded, lock: fs::File) -> Result<Option<(i32, bool)>> {
        let (program, args) = recorded
            .command
            .split_first()
            .ok_or("The saved launch command is empty.")?;
        let mut command = Command::new(program);
        command
            .args(args)
            .env_clear()
            .envs(recorded.env.iter().map(|(name, value)| (name, value)))
            .envs(self.env.iter().filter(|(name, _)| from_steam(name)))
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        // macOS deletes this folder when the Mac restarts.
        if let Ok(temp) = run(Command::new("/usr/bin/getconf").arg("DARWIN_USER_TEMP_DIR")) {
            block_loader_links(Path::new(program), Path::new(temp.trim()));
        }
        // Only watch a game process this launch starts, not one left over.
        let old_games = self.game_processes();
        // The game could draw before this program gets to run again.
        let began = SystemTime::now();
        let Ok(mut game) = command.spawn() else {
            self.log("couldn't start");
            return Ok(None);
        };
        // Like Bridgeplay, only hold this until the game starts.
        drop(lock);
        self.log_at("start", began);
        // Like Bridgeplay, keep the Mac awake while the game is open.
        let _ = Command::new("/usr/bin/caffeinate")
            .args(["-d", "-i", "-w", &game.id().to_string()])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn();

        let started = Instant::now();
        // Wine was closed or started early for this game, so the first server
        // seen from here on is the game's. No other one is ever closed.
        let mut server = None;
        let mut was_stopped = false;
        let mut stopped = None;
        // After the game quits, Wine keeps its services and Bridgeplay's Steam
        // helper open for 30 seconds, and Steam waits for them. So once the
        // game has quit, close them.
        let mut game_pid = None;
        let mut game_quit = false;
        let mut closed_wine = false;
        let mut last_look = Instant::now();
        let mut watch = CrashWatch::new(self.wine_log_file(), self.debugger_output(), began);
        let mut crashed = false;
        // When the game was first seen to have crashed and closed.
        let mut crash_closed = None;
        let status = loop {
            if server.is_none()
                && let Wine::Open(socket) = self.wine_server()
            {
                server = Some(socket);
            }
            if !game_quit && game_pid.is_none() && last_look.elapsed() > Duration::from_millis(500)
            {
                game_pid = self
                    .game_processes()
                    .into_iter()
                    .find(|pid| !old_games.contains(pid));
                last_look = Instant::now();
            }
            // SAFETY: signal 0 only checks whether the process is still there.
            if let Some(pid) = game_pid
                && unsafe { kill(pid, 0) } != 0
            {
                self.log("game quit");
                // If the program this started has already ended too, its exit
                // code isn't from closing Wine. Wine is then closed below.
                closed_wine =
                    check(&mut game)?.is_none() && self.close_wine(recorded, server.as_deref());
                game_pid = None;
                game_quit = true;
            }
            // Once the game has quit, Wine is closed above, whatever ended it. But
            // that can fail, and a Mac that doesn't show the game's process never
            // gets there. So if the program this started stays open after a crash,
            // it's stuck too. The log is still looked at after that, so this only
            // counts once.
            let found = watch.look(self.waits.crashed, || game_pid.is_some());
            let is_stuck = match found {
                Some(Crash::GameStuck) => true,
                Some(Crash::GameClosed) => {
                    let since: &mut Instant = crash_closed.get_or_insert_with(Instant::now);
                    !crashed && since.elapsed() >= self.waits.closing
                }
                _ => false,
            };
            if let Some(found) = found
                && (is_stuck || found == Crash::Unknown)
            {
                self.log(found.step());
            }
            if is_stuck {
                crashed = true;
                self.keep_crash_log(began, false);
            }
            let stop = STOP.swap(false, Ordering::Relaxed);
            if stop || is_stuck {
                self.log("stopping");
                was_stopped |= stop;
                // After a crash, another session could have started the game since.
                if stop || self.is_open(server.as_deref()) {
                    self.stop_game();
                }
                self.close_wine(recorded, server.as_deref());
                stopped = Some(Instant::now());
            }
            // If Wine couldn't close it, close the program this started.
            if stopped.is_some_and(|time| time.elapsed() > Duration::from_secs(5)) {
                let _ = game.kill();
                stopped = None;
            }
            if let Some(status) = check(&mut game)? {
                break status;
            }
            thread::sleep(Duration::from_millis(2));
        };
        // Close anything the game left running, as Bridgeplay does.
        self.close_wine(recorded, server.as_deref());
        self.log("ended");
        let code = exit_code(status);
        let ended_well = !crashed
            && (was_stopped
                || STOP.load(Ordering::Relaxed)
                || ended_well(code, started.elapsed(), closed_wine));
        if !crashed {
            self.keep_crash_log(began, ended_well);
        }
        Ok(Some((code, ended_well)))
    }

    fn closing_lock(&self) -> io::Result<fs::File> {
        fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(self.tool.join("closing.lock"))
    }

    /// Closes the game itself straight away. Wine closes it too, but more
    /// slowly, and Steam only says the game has closed about two seconds after
    /// its last process ends. Only a game using this Wine prefix is closed.
    fn stop_game(&self) {
        for pid in self.game_processes() {
            // SAFETY: this only sends a signal to the game's own process.
            unsafe { kill(pid, SIGKILL) };
        }
    }

    /// The game's own Windows process, but only if it uses this Wine prefix.
    fn game_processes(&self) -> Vec<c_int> {
        let games = self.wine_processes(r"^[A-Za-z]:\\.*\\JustCause3\.exe");
        games.into_iter().map(|(pid, _)| pid).collect()
    }

    /// The processes whose commands match `pattern`, but only if they use this
    /// Wine prefix.
    fn wine_processes(&self, pattern: &str) -> Vec<(c_int, Process)> {
        let prefix = self.data().join("pfx");
        let wanted = [b"WINEPREFIX=".as_slice(), prefix.as_os_str().as_bytes()].concat();
        let found = run(Command::new("/usr/bin/pgrep").args(["-f", pattern])).unwrap_or_default();
        found
            .lines()
            .filter_map(|pid| pid.parse::<c_int>().ok())
            .filter_map(|pid| Some((pid, process(pid)?)))
            .filter(|(_, process)| process.env.contains(&wanted))
            .collect()
    }

    /// Closes every program in this Wine prefix straight away, for when Wine
    /// can't. Wine's server saves its settings and closes by itself once they've
    /// gone, so it's only closed too if `and_server` is set. Other programs that
    /// were only given the prefix, such as a script, are left alone. Does nothing
    /// if `server` has already closed, as the programs could then belong to
    /// another session. Returns whether it was still open.
    fn kill_wine(&self, server: Option<&str>, and_server: bool) -> bool {
        let mut programs = self.wine_processes(r"^[A-Za-z]:\\|wine");
        programs.retain(|(_, process)| {
            let name = process.path.file_name().unwrap_or_default();
            let is_wine = WINE_PROGRAMS.iter().any(|program| name == *program);
            (is_wine || is_windows_path(&process.args))
                && (and_server || !name.as_bytes().starts_with(b"wineserver"))
        });
        // Only one server can be open at a time. If it's this one after the
        // programs were found, they're all from its session.
        if !self.is_open(server) {
            return false;
        }
        for (pid, _) in programs {
            // SAFETY: this only sends a signal to a process in this prefix.
            unsafe { kill(pid, SIGKILL) };
        }
        true
    }

    /// Whether `server` is the Wine server that's open now.
    fn is_open(&self, server: Option<&str>) -> bool {
        matches!(self.wine_server(), Wine::Open(open) if Some(open.as_str()) == server)
    }

    /// Closes the game's Wine, which closes the game and everything else it
    /// started at once. Does nothing if `server` has already closed, as any
    /// other server belongs to another program. This runs in the background,
    /// because Wine can take most of a second to save its settings, and Steam
    /// doesn't need to wait for that. Wine's command keeps the lock until it
    /// finishes, even after this exits. Returns whether this started closing it.
    fn close_wine(&self, recorded: &Recorded, server: Option<&str>) -> bool {
        if !self.is_open(server) {
            return false;
        }
        let server = recorded.env.iter().find(|(name, _)| name == "WINESERVER");
        let (Some((_, server)), Ok(lock)) = (server, self.closing_lock()) else {
            return false;
        };
        // If it's already closing, don't start again.
        lock.try_lock().is_ok()
            && Command::new(server)
                .arg("-k")
                .env_clear()
                .envs(recorded.env.iter().map(|(name, value)| (name, value)))
                .stdin(Stdio::from(lock))
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .process_group(0)
                .spawn()
                .is_ok()
    }

    /// Bridgeplay's own lock on the game's Wine files, which it holds while it
    /// prepares them. `None` if another launch has it, or if Bridgeplay's app
    /// is replacing the files. It's released when the file is dropped, and
    /// programs that this starts don't keep it.
    fn lock_prefix(&self) -> Option<fs::File> {
        let data = self.data();
        let rebuild = data.join(".notproton-rebuild.lock");
        if fs::symlink_metadata(&rebuild).is_ok() {
            open_lock(&rebuild)?.try_lock().ok()?;
        }
        let lock = open_lock(&data.join(".notproton-prefix.lock"))?;
        lock.try_lock().ok()?;
        Some(lock)
    }

    /// Finds Wine's server for the game's Wine files, the way Wine does.
    fn wine_server(&self) -> Wine {
        let Ok(pfx) = fs::metadata(self.data().join("pfx")) else {
            return Wine::Unknown;
        };
        let folder = format!("server-{:x}-{:x}", pfx.dev(), pfx.ino());
        let folder = self.wine_servers.join(folder);
        let user = user_id();
        for folder in [&self.wine_servers, &folder] {
            match fs::symlink_metadata(folder) {
                Ok(found) if found.is_dir() && found.uid() == user => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => return Wine::Closed,
                _ => return Wine::Unknown,
            }
        }
        // A server holds this lock for as long as it runs.
        match is_locked(&folder.join("lock")) {
            Ok(true) => {}
            Ok(false) => return Wine::Closed,
            Err(error) if error.kind() == io::ErrorKind::NotFound => return Wine::Closed,
            Err(_) => return Wine::Unknown,
        }
        match fs::symlink_metadata(folder.join("socket")) {
            Ok(socket) if socket.file_type().is_socket() && socket.uid() == user => {
                Wine::Open(format!(
                    "{}:{}:{}",
                    socket.dev(),
                    socket.ino(),
                    socket.st_birthtime()
                ))
            }
            _ => Wine::Unknown,
        }
    }

    /// Whether the game can start now. Either Wine is closed, or it's the Wine
    /// that this launcher started early for the game. Any other Wine, such as
    /// one that a full install check left open, is for Bridgeplay to deal with.
    fn wine_is_ready(&self) -> bool {
        match self.wine_server() {
            Wine::Unknown => false,
            Wine::Closed => {
                // This is about a Wine that has closed since.
                let _ = fs::remove_file(self.early_note());
                true
            }
            Wine::Open(socket) => self.started_early(&socket),
        }
    }

    /// Where `start_wine_early` describes the Wine that it started.
    fn early_note(&self) -> PathBuf {
        self.tool.join("early-wine")
    }

    /// Whether `start_wine_early` started this server, for the game that's
    /// starting now. An older one would have closed, unless another program is
    /// using it.
    fn started_early(&self, socket: &str) -> bool {
        let note = fs::read_to_string(self.early_note()).unwrap_or_default();
        let mut lines = note.lines();
        lines.next() == Some(socket)
            && lines
                .next()
                .and_then(seconds_since)
                .is_some_and(|age| age <= EARLY_PROGRAM + WINE_STAYS_OPEN)
    }

    /// Starting Wine while the last session is still closing could fail or
    /// lose its settings. This gives up after ten seconds, in case it's stuck.
    fn wait_for_wine_to_close(&self) {
        let Ok(lock) = self.closing_lock() else {
            return;
        };
        let began = Instant::now();
        while lock.try_lock().is_err() && began.elapsed() < Duration::from_secs(10) {
            thread::sleep(Duration::from_millis(10));
        }
    }

    /// Lets Bridgeplay do all of its usual steps. If the game draws something,
    /// saves the final command for next time.
    fn start_with_bridgeplay(&self, saved: &Path) -> Result<i32> {
        let record = self.tool.join("launch.partial");
        let _ = fs::remove_file(&record);
        let folder = self
            .copy_bridgeplay()
            .unwrap_or_else(|| self.bridgeplay.clone());
        // Only watch a game process this launch starts, not one left over.
        let old_games = self.game_processes();
        let began = SystemTime::now();
        let mut game = self
            .bridgeplay_command(&folder)
            .env("JUSTONMAC_RECORD", &record)
            .spawn()
            .map_err(|error| failed("run", &folder, error))?;
        // Bridgeplay can change files that the key covers, so this has to be
        // the key from after its steps, when it saves the command. If anything
        // changes while the game is open, the command might not match.
        let mut key_at_start = None;
        let mut was_stopped = false;
        let mut watch = CrashWatch::new(self.wine_log_file(), self.debugger_output(), began);
        let mut crashed = false;
        // The game's Wine server. Bridgeplay can close other ones before it starts
        // the game, so this is the one that's open once the script has saved the
        // command, just before it starts the game, or while the game is open. Only
        // this one's programs are ever closed.
        let mut server = None;
        let mut last_look = Instant::now();
        // When the script had to start closing, and how many of the steps below
        // have been taken since, if it's stuck.
        let mut closing = None;
        let mut forced = 0;
        let status = loop {
            // Once this is closing, a new server could be another session's.
            if server.is_none() && closing.is_none() {
                let mut has_started = record.exists();
                if !has_started && last_look.elapsed() > Duration::from_millis(500) {
                    let games = self.game_processes();
                    has_started = games.iter().any(|pid| !old_games.contains(pid));
                    last_look = Instant::now();
                }
                if has_started && let Wine::Open(socket) = self.wine_server() {
                    server = Some(socket);
                }
            }
            let found = if closing.is_none() {
                watch.look(self.waits.crashed, || !self.game_processes().is_empty())
            } else {
                None
            };
            if let Some(found) = found {
                self.log(found.step());
            }
            // Even if the game has closed, the script could wait for Wine's other
            // programs forever.
            let has_crashed = matches!(found, Some(Crash::GameStuck | Crash::GameClosed));
            if has_crashed {
                crashed = true;
                self.keep_crash_log(began, false);
            }
            let stop = STOP.swap(false, Ordering::Relaxed);
            if stop || has_crashed {
                was_stopped |= stop;
                closing.get_or_insert_with(Instant::now);
                // The script closes whichever Wine is open when it's asked to stop.
                // After a crash, that could be another session's.
                let is_safe = match self.wine_server() {
                    Wine::Closed => true,
                    Wine::Open(open) => server.as_ref() == Some(&open),
                    Wine::Unknown => false,
                };
                if stop || is_safe {
                    // SAFETY: this process hasn't been waited for, so its number
                    // can't belong to another one.
                    unsafe { kill(game.id() as c_int, SIGTERM) };
                } else {
                    self.log("the open Wine isn't known to be the game's, leaving it open");
                }
            }
            // The script waits for Wine to close, however long that takes. If
            // that's too long, close Wine's programs, so that it can go on. If
            // another session has started Wine since, only close the script.
            let waited = closing.map_or(Duration::ZERO, |since: Instant| since.elapsed());
            if forced == 0 && waited > self.waits.closing {
                if self.kill_wine(server.as_deref(), false) {
                    self.log("Wine didn't close, closed its programs");
                }
                forced = 1;
            } else if forced == 1 && waited > self.waits.closing + Duration::from_secs(5) {
                if self.kill_wine(server.as_deref(), true) {
                    self.log("Wine still didn't close, closed everything");
                } else {
                    self.log("Bridgeplay's script didn't end, closing it");
                }
                let _ = game.kill();
                forced = 2;
            }
            if let Some(status) = check(&mut game)? {
                break status;
            }
            if key_at_start.is_none() && record.exists() {
                key_at_start = Some(self.launch_key());
            }
            thread::sleep(Duration::from_millis(10));
        };
        if crashed || forced == 2 {
            // Bridgeplay takes this for a normal Stop, or had no time to say how
            // the game ended. Without a record, it does all of its steps next time.
            let _ = fs::remove_file(self.last_launch());
        }
        if !crashed {
            self.keep_crash_log(began, was_stopped || status.success());
        }
        if let Ok(command) = fs::read(&record)
            && parse(&command).is_some()
            && self.drew_since(began)
            && !shows_crash(&self.wine_log())
            && let Some(key) = self.launch_key()
            && key_at_start == Some(Some(key.clone()))
        {
            let data = [key.as_bytes(), b"\0\0", &command].concat();
            let _ = write_private(&record, &data).and_then(|()| fs::rename(&record, saved));
        }
        let _ = fs::remove_file(&record);
        Ok(exit_code(status))
    }

    /// Copies Bridgeplay's tool, and changes the copy to save its command, and
    /// to leave on the setting that ends a crashed game.
    /// Bridgeplay's own files are never changed. Its folder name stays the
    /// same, because the script uses it.
    pub fn copy_bridgeplay(&self) -> Option<PathBuf> {
        let script = fs::read_to_string(self.bridgeplay.join("run")).ok()?;
        if script.matches(START).count() != 1 {
            return None;
        }
        let copies = self.tool.join("recorder");
        let copy = copies.join(self.bridgeplay.file_name()?);
        let _ = fs::remove_dir_all(&copies);
        fs::create_dir_all(&copy).ok()?;
        for file in fs::read_dir(&self.bridgeplay).ok()? {
            let path = file.ok()?.path();
            if path.is_file() && !path.ends_with("run") {
                fs::copy(&path, copy.join(path.file_name()?)).ok()?;
            }
        }
        if !script.contains(ASK_ABOUT_CRASHES) {
            self.log("Bridgeplay's crash settings weren't found, a crashed game could stay open");
        }
        let run = copy.join("run");
        let end_crashed_games = format!(r#"'"Auto"="1"' '"Debugger"={DEBUGGER}'"#);
        let script = script
            .replace(START, &format!("{SAVE}{START}"))
            .replace(ASK_ABOUT_CRASHES, &end_crashed_games);
        fs::write(&run, script).ok()?;
        fs::set_permissions(&run, fs::Permissions::from_mode(0o755)).ok()?;
        Some(copy)
    }

    /// Wine's log, which each launch replaces.
    fn wine_log(&self) -> String {
        String::from_utf8_lossy(&fs::read(self.wine_log_file()).unwrap_or_default()).into_owned()
    }

    fn wine_log_file(&self) -> PathBuf {
        self.bridgeplay_data
            .join(format!("launchers/{GAME_ID}/bridgeplay-wine.log"))
    }

    /// Where Wine's debugger saves what it finds about a crash.
    fn debugger_output(&self) -> PathBuf {
        self.data().join(DEBUGGER_OUTPUT)
    }

    /// Keeps a copy of Wine's log if the start at `began` ended badly, or the
    /// log shows a crash, with what Wine's debugger found after it. Without
    /// one, the next launch would clear them. If this fails, only the launcher's
    /// own log says so.
    fn keep_crash_log(&self, began: SystemTime, ended_well: bool) {
        let log = self.wine_log_file();
        // If the game never got as far as Wine, the log is from an older start.
        if !changed_since(&log, began) || (ended_well && !shows_crash(&self.wine_log())) {
            return;
        }
        let debugger = self.debugger_output();
        let debugger = changed_since(&debugger, began)
            .then(|| fs::read(debugger).ok())
            .flatten();
        match save_crash_log(&log, debugger.as_deref(), &self.crash_logs) {
            Ok(saved) => self.log(&format!("saved Wine's log as {}", saved.display())),
            Err(error) => self.log(&format!("couldn't save Wine's log: {error}")),
        }
    }

    /// Whether the game has drawn anything since `began`.
    fn drew_since(&self, began: SystemTime) -> bool {
        let began = began.duration_since(UNIX_EPOCH).unwrap_or_default();
        drew_after(&self.wine_log(), began.as_millis())
    }

    /// Saves when each step happened, for tools/load-times.py.
    fn log(&self, step: &str) {
        self.log_at(step, SystemTime::now());
    }

    fn log_at(&self, step: &str, time: SystemTime) {
        let path = self.data().join("justonmac-launch.log");
        let is_big = fs::metadata(&path).is_ok_and(|file| file.len() > 64 * 1024);
        let now = time.duration_since(UNIX_EPOCH).unwrap_or_default();
        let _ = fs::OpenOptions::new()
            .create(true)
            .write(true)
            .append(!is_big)
            .truncate(is_big)
            .open(path)
            .and_then(|mut file| writeln!(file, "{} {step}", now.as_millis()));
    }
}

/// What `CrashWatch` found out about a crash.
#[derive(Clone, Copy, PartialEq)]
enum Crash {
    /// The game crashed, and is still open.
    GameStuck,
    /// The game crashed, and has closed, or this Mac doesn't show its process.
    GameClosed,
    /// A program crashed, and Wine's debugger didn't say which one.
    Unknown,
}

impl Crash {
    /// What the launcher's log says about it.
    fn step(self) -> &'static str {
        match self {
            Self::GameStuck => "the game crashed but stayed open",
            Self::GameClosed => "the game crashed, closing Wine",
            Self::Unknown => "a program crashed, but it isn't known if it was the game",
        }
    }
}

/// Follows Wine's log while the game is open, to notice if the game crashes.
struct CrashWatch {
    log: PathBuf,
    debugger_output: PathBuf,
    /// When this start began. The log is from an older one until it changes.
    began: SystemTime,
    /// How much of the log has been read, and the start of an unfinished line.
    read: u64,
    unfinished: Vec<u8>,
    last_look: Instant,
    /// When a crash was first seen in the log.
    crashed: Option<SystemTime>,
    /// When Wine's debugger was first seen to name the game.
    game_crashed: Option<Instant>,
    /// Whether `look` has returned these.
    said_unknown: bool,
    said_stuck: bool,
}

impl CrashWatch {
    fn new(log: PathBuf, debugger_output: PathBuf, began: SystemTime) -> Self {
        Self {
            log,
            debugger_output,
            began,
            read: 0,
            unfinished: Vec::new(),
            last_look: Instant::now(),
            crashed: None,
            game_crashed: None,
            said_unknown: false,
            said_stuck: false,
        }
    }

    /// Looks for a crash, about once a second. The game only counts as stuck
    /// `wait` after Wine's debugger named it, and that's only returned once. So
    /// is a crash that the debugger hasn't explained after `wait`. The debugger
    /// could be slow, or a helper that the game can go on without could have
    /// crashed, so this keeps looking.
    fn look(&mut self, wait: Duration, is_open: impl FnOnce() -> bool) -> Option<Crash> {
        if self.said_stuck || self.last_look.elapsed() < Duration::from_secs(1) {
            return None;
        }
        self.last_look = Instant::now();
        // If the log can't be read now, try again at the next look.
        let _ = self.read_new_lines();
        // Once the debugger has named the game, that stays known, even if the
        // log is emptied since.
        if self.game_crashed.is_none() {
            let crashed = self.crashed?;
            match self.was_the_game(crashed) {
                Some(true) => self.game_crashed = Some(Instant::now()),
                // The game could still crash later.
                Some(false) => return None,
                None if self.said_unknown || crashed.elapsed().unwrap_or_default() < wait => {
                    return None;
                }
                None => {
                    self.said_unknown = true;
                    return Some(Crash::Unknown);
                }
            }
        }
        if !is_open() {
            return Some(Crash::GameClosed);
        }
        self.said_stuck = self.game_crashed.is_some_and(|time| time.elapsed() >= wait);
        self.said_stuck.then_some(Crash::GameStuck)
    }

    /// Whether Wine's debugger says that the game is the program that crashed.
    /// `None` if it hasn't said which one did.
    fn was_the_game(&self, crashed: SystemTime) -> Option<bool> {
        // The log is only looked at every second, so the debugger could have
        // started just before the crash was seen. Older output is about another
        // crash.
        if !changed_since(&self.debugger_output, crashed - Duration::from_secs(2)) {
            return None;
        }
        let output = fs::read(&self.debugger_output).ok()?;
        names_the_game(&String::from_utf8_lossy(&output))
    }

    fn read_new_lines(&mut self) -> io::Result<()> {
        // If more than this is new, the next look goes on from there.
        const MOST: u64 = 4 * 1024 * 1024;
        let mut log = fs::File::open(&self.log)?;
        let details = log.metadata()?;
        if details.modified()? < self.began {
            return Ok(());
        }
        // The log was emptied, so everything in it is new.
        if details.len() < self.read {
            self.read = 0;
            self.unfinished.clear();
            self.crashed = None;
        }
        log.seek(SeekFrom::Start(self.read))?;
        self.read += log.take(MOST).read_to_end(&mut self.unfinished)? as u64;
        let Some(end) = self.unfinished.iter().rposition(|&byte| byte == b'\n') else {
            return Ok(());
        };
        let lines: Vec<u8> = self.unfinished.drain(..=end).collect();
        let lines = String::from_utf8_lossy(&lines);
        if UNHANDLED.iter().any(|message| lines.contains(message)) {
            self.crashed.get_or_insert_with(SystemTime::now);
        }
        Ok(())
    }
}

/// Whether a file has changed since `time`. Some disks only save times to the
/// second.
fn changed_since(path: &Path, time: SystemTime) -> bool {
    fs::metadata(path)
        .and_then(|file| file.modified())
        .is_ok_and(|changed| changed + Duration::from_secs(1) >= time)
}

/// Copies Wine's log to `folder`, named after the Mac's local time, and adds
/// what Wine's debugger found. Then deletes the oldest copies there. Returns the
/// new one.
fn save_crash_log(log: &Path, debugger: Option<&[u8]>, folder: &Path) -> Result<PathBuf> {
    let time = run(Command::new("/bin/date").arg("+%Y%m%d-%H%M%S"))?;
    let saved = folder.join(format!("crash-{}.log", time.trim()));
    fs::create_dir_all(folder).map_err(|error| failed("create", folder, error))?;
    if let Err(error) = fs::copy(log, &saved) {
        let _ = fs::remove_file(&saved);
        return Err(failed("save", &saved, error));
    }
    if let Some(found) = debugger {
        // Wine's log is still worth keeping if this can't be added.
        let _ = fs::OpenOptions::new()
            .append(true)
            .open(&saved)
            .and_then(|mut file| file.write_all(&[b"\n=== Wine's debugger ===\n", found].concat()));
    }
    // Their names are in order of time. The new one is always kept, even if the
    // Mac's clock was ahead when the others were saved.
    let mut others: Vec<_> = fs::read_dir(folder)
        .into_iter()
        .flatten()
        .filter_map(|file| Some(file.ok()?.path()))
        .filter(|path| *path != saved && is_crash_log(path))
        .collect();
    others.sort_unstable();
    for old in others.iter().rev().skip(CRASH_LOGS - 1) {
        let _ = fs::remove_file(old);
    }
    Ok(saved)
}

/// Whether a file has a name that `save_crash_log` gives, such as
/// crash-20261227-143800.log. Anything else in that folder is left alone.
fn is_crash_log(path: &Path) -> bool {
    let name = path.file_name().and_then(OsStr::to_str).unwrap_or_default();
    let time = name
        .strip_prefix("crash-")
        .and_then(|name| name.strip_suffix(".log"))
        .and_then(|time| time.split_once('-'));
    let digits =
        |text: &str, length| text.len() == length && text.bytes().all(|byte| byte.is_ascii_digit());
    time.is_some_and(|(day, time)| digits(day, 8) && digits(time, 6))
}

/// Sets values in one key of a Wine registry file, and adds what's missing.
/// `key` and `values` are written as in the file, where a backslash in a key's
/// name is doubled. Everything else in the file stays as it was. Returns
/// whether anything changed.
pub fn set_registry_values(
    file: &mut Vec<u8>,
    key: &str,
    values: &[(&str, &str)],
    now: SystemTime,
) -> bool {
    // Wine doesn't care about the case of names.
    let starts_with = |line: &[u8], start: &str| {
        line.get(..start.len())
            .is_some_and(|found| found.eq_ignore_ascii_case(start.as_bytes()))
    };
    let header = format!("[{key}]");
    let found = lines_from(file, 0).find(|line| starts_with(&file[line.clone()], &header));
    let Some(header) = found else {
        if !file.ends_with(b"\n") {
            file.push(b'\n');
        }
        // When the key was last changed: in seconds since 1970, then in tenths
        // of a microsecond since 1601, as Windows counts.
        let now = now.duration_since(UNIX_EPOCH).unwrap_or_default();
        let windows = (now.as_nanos() / 100) + 116_444_736_000_000_000;
        let mut added = format!("\n{header} {}\n#time={windows:x}\n", now.as_secs());
        for (name, value) in values {
            added += &format!("\"{name}\"={value}\n");
        }
        file.extend_from_slice(added.as_bytes());
        return true;
    };
    let mut changed = false;
    for (name, value) in values {
        let name = format!("\"{name}\"=");
        let mut old: Option<Range<usize>> = None;
        let mut end = header.end;
        for line in lines_from(file, header.end) {
            let text = file[line.clone()].trim_ascii_end();
            // The next key.
            if text.starts_with(b"[") {
                break;
            }
            let text_end = line.start + text.len();
            if let Some(old) = &mut old {
                old.end = text_end;
            } else if starts_with(text, &name) {
                old = Some(line.start + name.len()..text_end);
            }
            // A long value can go on after a backslash at the end of a line.
            if old.is_some() && !text.ends_with(b"\\") {
                break;
            }
            // A blank line comes before the next key.
            if !text.is_empty() {
                end = line.end;
            }
        }
        match old {
            Some(old) if &file[old.clone()] == value.as_bytes() => continue,
            Some(old) => {
                file.splice(old, value.bytes());
            }
            None => {
                let line_break = if file[..end].ends_with(b"\n") {
                    ""
                } else {
                    "\n"
                };
                let added = format!("{line_break}{name}{value}\n");
                file.splice(end..end, added.into_bytes());
            }
        }
        changed = true;
    }
    changed
}

/// Where each line is, from `start` on, with its line break.
fn lines_from(file: &[u8], start: usize) -> impl Iterator<Item = Range<usize>> {
    let mut end = start;
    file[start..]
        .split_inclusive(|&byte| byte == b'\n')
        .map(move |line| {
            let start = end;
            end += line.len();
            start..end
        })
}

/// Gives `each` the lines of one of Bridgeplay's settings files, if Bridgeplay
/// would read it: a regular file, or a link to one, of at most `limit` bytes.
/// Like Bridgeplay, this checks a link's own size, not its file's. The file can
/// be any size then, so this only reads the first 1 MiB. As in Bridgeplay's
/// shell, a line ends at a NUL, and the spaces around it don't count.
fn read_settings(path: &Path, limit: u64, mut each: impl FnMut(&str)) {
    // Opening another kind of file, such as a pipe, could wait forever.
    let is_read =
        path.is_file() && fs::symlink_metadata(path).is_ok_and(|file| file.len() <= limit);
    let mut data = Vec::new();
    if is_read && let Ok(file) = fs::File::open(path) {
        let _ = file.take(1024 * 1024).read_to_end(&mut data);
    }
    // Bridgeplay doesn't need the file to be valid UTF-8.
    for line in String::from_utf8_lossy(&data).split('\n') {
        let line = line.split('\0').next().unwrap_or_default();
        each(line.trim_matches(|c: char| c.is_ascii_whitespace() || c == '\x0b'));
    }
}

/// A line of one of Bridgeplay's per-game files, read as Bridgeplay reads it:
/// the key, without BRIDGEPLAY_, and the value. `None` for comments and keys
/// that Bridgeplay rejects, such as `NOTPROTON_FPS_LIMIT` or `FPS_LIMIT =60`.
/// Bridgeplay also rejects values with quotes, `$(`, backticks or control
/// characters, or over 1024 characters.
fn fix_setting(line: &str) -> Option<(&str, &str)> {
    let (key, value) = line.split_once('=')?;
    let key_is_valid = key.starts_with(|c: char| c.is_ascii_uppercase())
        && key
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_');
    let value_is_valid = value.len() <= 1024
        && !value.contains(['`', '"', '\''])
        && !value.contains("$(")
        && !value.chars().any(char::is_control);
    let key = match key.strip_prefix("BRIDGEPLAY_") {
        Some(short @ ("FPS_LIMIT" | "FPS_LIMIT_OFF" | "FRAMEGEN" | "SUSTAINED")) => short,
        _ => key,
    };
    (key_is_valid && value_is_valid).then_some((key, value))
}

/// 0 or 1, as Bridgeplay's files take for FPS_LIMIT_OFF and SUSTAINED.
fn is_switch(value: &str) -> bool {
    matches!(value, "0" | "1")
}

/// The frame generation values Bridgeplay's files accept: 0 (off), 1, 2, 3
/// or adaptive.
fn is_frame_generation_setting(value: &str) -> bool {
    matches!(value, "0" | "1" | "2" | "3" | "adaptive")
}

/// Off, as Bridgeplay reads a launch option: empty, 0, off, false or no, in
/// any case.
fn is_off(value: &str) -> bool {
    let value = value.to_ascii_lowercase();
    matches!(value.as_str(), "" | "0" | "off" | "false" | "no")
}

/// Bridgeplay's frame limits: 0 (none), display, half, or 10 to 360 FPS.
fn is_frame_limit(value: &str) -> bool {
    let number = !value.starts_with('0')
        && value.bytes().all(|b| b.is_ascii_digit())
        && value
            .parse::<u16>()
            .is_ok_and(|fps| (10..=360).contains(&fps));
    matches!(value, "0" | "display" | "half") || number
}

/// Where the 0 or 1 of the game's VSync setting is, if it's there exactly once.
pub fn vsync_value(settings: &str) -> Option<usize> {
    let key = "\"DisplayVSync\"";
    if settings.matches(key).count() != 1 {
        return None;
    }
    let after = settings.find(key)? + key.len();
    let rest = &settings[after..];
    let colon = rest.trim_start();
    let value = colon.strip_prefix(':')?.trim_start();
    let at = settings.len() - value.len();
    let digit = value.as_bytes().first()?;
    // The whole value, not the start of a number such as 1.5 or 1e1.
    let ends = value
        .as_bytes()
        .get(1)
        .is_none_or(|next| matches!(next, b',' | b'}' | b' ' | b'\t' | b'\r' | b'\n'));
    (matches!(digit, b'0' | b'1') && ends).then_some(at)
}

pub fn drew_after(log: &str, milliseconds: u128) -> bool {
    log.lines()
        .filter(|line| line.contains("hook_next_drawable") && line.contains("drawable=yes"))
        .filter_map(|line| line.rsplit_once("t=")?.1.trim().parse::<u128>().ok())
        .any(|time| time >= milliseconds)
}

/// What Wine's log says when a program has crashed, rather than when something
/// couldn't be loaded, which a program can carry on after.
const UNHANDLED: [&str; 4] = [
    "Unhandled page fault",
    "Unhandled exception",
    "Unhandled illegal instruction",
    "Unhandled stack overflow",
];

/// Whether Wine's log has one of the messages that Bridgeplay counts as a crash,
/// in its script's `wine_crash_pattern`.
pub fn shows_crash(log: &str) -> bool {
    const ANYWHERE: [&str; 3] = [
        "err:module:import_dll",
        "err:module:LdrInitializeThunk",
        "wine client error",
    ];
    const AT_START: [&str; 4] = [
        "wine: Call from",
        "wine: could not",
        "wine: cannot",
        "wine: failed",
    ];
    log.lines().any(|line| {
        UNHANDLED
            .iter()
            .chain(&ANYWHERE)
            .any(|message| line.contains(message))
            || AT_START.iter().any(|message| line.starts_with(message))
    })
}

/// Whether the output of Wine's debugger says that the game is the program that
/// crashed. It marks that program, such as `00000020 (D) C:\helper.exe`, near the
/// end. Only the file's own name counts, not its folders. `None` if there's no
/// whole line like that yet.
pub fn names_the_game(output: &str) -> Option<bool> {
    let program = output.split_inclusive('\n').find_map(|line| {
        let (id, program) = line.strip_suffix('\n')?.split_once(" (D) ")?;
        let is_id = !id.is_empty() && id.bytes().all(|byte| byte.is_ascii_hexdigit());
        is_id.then(|| program.trim_end())
    })?;
    let name = program.rsplit(['\\', '/']).next()?;
    Some(name.eq_ignore_ascii_case("JustCause3.exe"))
}

/// Whether the exit code of a game that Steam didn't stop fits one that ended
/// well. As in Bridgeplay, only 0 does. But if this launcher closed Wine, the
/// code can be from that instead: 0, 1, or a signal that closes programs. That
/// says nothing about the game, so then a short one doesn't count, and only
/// Wine's log can show that a longer one crashed.
pub fn ended_well(code: i32, ran: Duration, closed_wine: bool) -> bool {
    match code {
        0 => !closed_wine || ran >= SHORT_GAME,
        1 | 129 | 130 | 131 | 137 | 143 => closed_wine && ran >= SHORT_GAME,
        _ => false,
    }
}

/// Variables such as SteamAppId and SteamUser, but not STEAM_COMPAT_APP_ID.
fn from_steam(name: &OsStr) -> bool {
    name.as_bytes().starts_with(b"Steam")
}

/// Whether Bridgeplay uses this variable to build its final command.
fn affects_launch(name: &OsStr) -> bool {
    // Bridgeplay only uses this to choose drive S:, and Steam sometimes leaves
    // it out. If the game moves, its own path changes too.
    if name == "STEAM_COMPAT_LIBRARY_PATHS" {
        return false;
    }
    let families = [
        "STEAM_",
        "BRIDGEPLAY_",
        "NOTPROTON_",
        "SDL_",
        "WINE",
        "CX_",
        "ROSETTA_",
        "FEX_",
        "DYLD_",
        "D3DM_",
        "DXMT_",
        "DXVK_",
        "VKD3D_",
        "MVK_",
        "MTL_",
        "STAGING_",
        "LC_",
    ];
    let single = [
        "HOME",
        "USER",
        "LOGNAME",
        "SHELL",
        "TMPDIR",
        "PATH",
        "LANG",
        "TZ",
        "__CF_USER_TEXT_ENCODING",
    ];
    let name = name.to_string_lossy();
    single.contains(&name.as_ref()) || families.iter().any(|family| name.starts_with(family))
}

/// Stops Wine from starting the game from a link outside its app, which would
/// turn off Game Mode. Wine keeps those links in a folder named after its
/// program, so Bridgeplay makes that folder empty and read-only at each full
/// launch, if the app holds its own copy of Wine's program. This does the same.
pub fn block_loader_links(launcher: &Path, temp: &Path) {
    let wine = launcher.with_file_name("wine");
    let ntdll = launcher.with_file_name("ntdll.so");
    let setting = format!("export WINELOADER=\"{}\"", wine.display());
    let uses_wine = fs::read_to_string(launcher).is_ok_and(|script| script.contains(&setting));
    // Otherwise, this is a link.
    let holds_ntdll = fs::symlink_metadata(ntdll).is_ok_and(|file| file.is_file());
    let Ok(file) = fs::metadata(&wine) else {
        return;
    };
    if !uses_wine || !holds_ntdll {
        return;
    }
    let folder = temp.join(format!(
        "winetemp-{}-{}-{}-{}",
        file.ino(),
        file.size(),
        file.mtime(),
        file.mtime_nsec()
    ));
    let allow = |mode| fs::set_permissions(&folder, fs::Permissions::from_mode(mode));
    match fs::symlink_metadata(&folder) {
        Ok(found) if !found.is_dir() => return,
        Ok(_) => {
            let _ = allow(0o700);
            for link in fs::read_dir(&folder).into_iter().flatten().flatten() {
                let _ = fs::remove_file(link.path());
            }
        }
        Err(_) => {
            let _ = fs::create_dir(&folder);
        }
    }
    let _ = allow(0o500);
}

fn is_game(arg: &OsStr) -> bool {
    arg.as_bytes().ends_with(b"JustCause3.exe")
}

fn after_key(data: &[u8]) -> Option<&[u8]> {
    let end = data.windows(2).position(|pair| pair == b"\0\0")?;
    Some(&data[end + 2..])
}

/// Reads NUL-separated variables, then the command.
pub fn parse(data: &[u8]) -> Option<Recorded> {
    let items: Vec<_> = data.strip_suffix(b"\0")?.split(|&byte| byte == 0).collect();
    let is_name = |name: &[u8]| {
        !name.is_empty()
            && !name[0].is_ascii_digit()
            && name.iter().all(|&b| b == b'_' || b.is_ascii_alphanumeric())
    };
    let mut env = Vec::new();
    let mut command = Vec::new();
    for item in items {
        let equals = item.iter().position(|&byte| byte == b'=');
        match equals {
            Some(at) if command.is_empty() && is_name(&item[..at]) => env.push((
                OsString::from_vec(item[..at].to_vec()),
                OsString::from_vec(item[at + 1..].to_vec()),
            )),
            _ => command.push(OsString::from_vec(item.to_vec())),
        }
    }
    // Each name once, so every check sees the value the game gets.
    let mut names: Vec<_> = env.iter().map(|(name, _)| name).collect();
    names.sort();
    if names.windows(2).any(|pair| pair[0] == pair[1]) {
        return None;
    }
    let has = |wanted: &str| env.iter().any(|(name, _)| name == wanted);
    let complete = has("WINEPREFIX") && has("WINESERVER");
    let runs_game = command.len() > 1
        && Path::new(&command[0]).is_absolute()
        && command.iter().any(|arg| is_game(arg));
    (complete && runs_game).then_some(Recorded { env, command })
}

/// Changes if the file is edited. Missing files count too. Bridgeplay
/// rewrites some files whenever Steam opens, so small files are compared by
/// what's in them. Large ones, such as Wine's libraries, are compared by
/// their size, time and place on disk, so reading them doesn't slow the start.
/// The disk's own number isn't included, as it can change when the Mac
/// restarts. Nor is when the file's details last changed, as that can change
/// when the file hasn't.
///
/// Where a link leads is included. Bridgeplay ignores some settings files if
/// they're links, and others if they're large and not links, so the same
/// contents can count in one form and not the other.
fn file_id(path: &Path) -> String {
    const SMALL: u64 = 1024 * 1024;
    let id = match fs::metadata(path) {
        Ok(file) if file.is_file() && file.size() <= SMALL => match fs::read(path) {
            Ok(data) => {
                let mut hasher = DefaultHasher::new();
                data.hash(&mut hasher);
                let mode = file.mode() & 0o7777;
                format!("{} {mode:o} {:x}", data.len(), hasher.finish())
            }
            Err(_) => "unreadable".to_string(),
        },
        Ok(file) => format!(
            "{} {} {}.{}",
            file.ino(),
            file.size(),
            file.mtime(),
            file.mtime_nsec()
        ),
        Err(_) => "missing".to_string(),
    };
    format!("{path:?} {:?} {id}\n", fs::read_link(path).ok())
}

/// Adds every file in `folder` and the folders in it, in order. Links are
/// added, not followed. Files for Wine's ARM version are left out, as this
/// Bridgeplay runs the game with the Intel one.
fn add_files_inside(folder: &Path, files: &mut Vec<PathBuf>) -> io::Result<()> {
    let mut inside = fs::read_dir(folder)?.collect::<io::Result<Vec<_>>>()?;
    inside.sort_by_key(fs::DirEntry::file_name);
    for file in inside {
        if file.file_type()?.is_dir() {
            if !file.file_name().as_bytes().starts_with(b"aarch64-") {
                add_files_inside(&file.path(), files)?;
            }
        } else {
            files.push(file.path());
        }
    }
    Ok(())
}

fn is_same_file(one: &Path, other: &Path) -> bool {
    match (fs::metadata(one), fs::metadata(other)) {
        (Ok(one), Ok(other)) => (one.dev(), one.ino()) == (other.dev(), other.ino()),
        _ => false,
    }
}

/// Whether Wine finished setting up these files. Bridgeplay checks for the
/// same DLLs before every launch, through Wine's own link to its C: drive.
fn has_core_files(pfx: &Path) -> bool {
    let settings = ["system.reg", "user.reg", "userdef.reg"]
        .iter()
        .all(|name| {
            fs::symlink_metadata(pfx.join(name)).is_ok_and(|file| file.is_file() && file.len() > 0)
        });
    let windows = pfx.join("dosdevices/c:/windows");
    let has_dlls = |folder: &str| {
        CORE_DLLS.iter().all(|dll| {
            windows
                .join(folder)
                .join(dll)
                .with_extension("dll")
                .is_file()
        })
    };
    settings && has_dlls("system32") && (!windows.join("syswow64").is_dir() || has_dlls("syswow64"))
}

/// Whether the user's folder in Wine is the one Bridgeplay sets up. Wine calls
/// the user "crossover", and Steam keeps saves in "steamuser", so without
/// Bridgeplay's link between them, the game wouldn't find its saves.
fn has_profile(pfx: &Path) -> bool {
    let users = pfx.join("drive_c/users");
    fs::symlink_metadata(users.join("steamuser")).is_ok_and(|folder| folder.is_dir())
        && fs::read_link(users.join("crossover")).is_ok_and(|link| link == Path::new("steamuser"))
}

/// Opens one of Bridgeplay's locks. Like Bridgeplay, this refuses anything
/// but a regular file.
fn open_lock(path: &Path) -> Option<fs::File> {
    const NO_LINKS: c_int = 0x100;
    if fs::symlink_metadata(path).is_ok_and(|file| !file.is_file()) {
        return None;
    }
    fs::OpenOptions::new()
        .create(true)
        .append(true)
        .custom_flags(NO_LINKS)
        .open(path)
        .ok()
}

/// Whether a program holds the lock on a Wine server's lock file.
fn is_locked(path: &Path) -> io::Result<bool> {
    const GET_LOCK: c_int = 7;
    const UNLOCKED: i16 = 2;
    const WRITE_LOCK: i16 = 3;
    let file = fs::File::open(path)?;
    let mut lock = FileLock {
        start: 0,
        length: 1,
        pid: 0,
        kind: WRITE_LOCK,
        whence: 0,
    };
    // SAFETY: the file is open, and this only fills in the lock's details.
    if unsafe { fcntl(file.as_raw_fd(), GET_LOCK, &raw mut lock) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(lock.kind != UNLOCKED)
}

fn user_id() -> u32 {
    // SAFETY: this only returns the user's number.
    unsafe { getuid() }
}

fn seconds_now() -> u64 {
    let now = SystemTime::now().duration_since(UNIX_EPOCH);
    now.unwrap_or_default().as_secs()
}

/// `None` if it isn't a time, or hasn't happened yet.
fn seconds_since(time: &str) -> Option<u64> {
    seconds_now().checked_sub(time.parse().ok()?)
}

/// Changes only if the folder is replaced, not when its contents change.
fn folder_id(path: &Path) -> Option<String> {
    let folder = fs::metadata(path).ok()?;
    Some(format!(
        "{path:?} {} {}.{}\n",
        folder.ino(),
        folder.st_birthtime(),
        folder.st_birthtime_nsec()
    ))
}

/// Swaps in a new version of a file, with the same permissions, so being
/// interrupted can't leave it half-written.
fn replace_file(path: &Path, data: &[u8]) -> io::Result<()> {
    let permissions = fs::metadata(path)?.permissions();
    let mut name = OsString::from(".");
    name.push(path.file_name().unwrap_or_default());
    name.push(format!(".justonmac-{}", std::process::id()));
    let partial = path.with_file_name(name);
    let saved = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&partial)
        .and_then(|mut new| {
            new.write_all(data)?;
            new.set_permissions(permissions)?;
            // The new version has to be on the disk before it's swapped in.
            new.sync_all()
        })
        .and_then(|()| fs::rename(&partial, path));
    if saved.is_err() {
        let _ = fs::remove_file(&partial);
    }
    saved
}

fn write_private(path: &Path, data: &[u8]) -> io::Result<()> {
    let _ = fs::remove_file(path);
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(path)?
        .write_all(data)
}

fn listen_for_stop() {
    for number in [SIGHUP, SIGINT, SIGTERM] {
        // SAFETY: the handler only sets an atomic value, which is allowed.
        unsafe { signal(number, stop_requested) };
    }
}

/// Another program's environment, if it's this user's.
pub fn environment(pid: c_int) -> Vec<Vec<u8>> {
    process(pid).map(|process| process.env).unwrap_or_default()
}

/// How a process was started.
struct Process {
    path: PathBuf,
    args: Vec<Vec<u8>>,
    env: Vec<Vec<u8>>,
}

/// Whether a process's own name for its program is a Windows path, as it is for
/// the Windows programs that Wine runs.
fn is_windows_path(args: &[Vec<u8>]) -> bool {
    args.first().is_some_and(|name| {
        name.first().is_some_and(u8::is_ascii_alphabetic) && name[1..].starts_with(b":\\")
    })
}

/// `None` if the process has ended, or belongs to another user.
fn process(pid: c_int) -> Option<Process> {
    const CTL_KERN: c_int = 1;
    const KERN_PROCARGS2: c_int = 49;
    let name = [CTL_KERN, KERN_PROCARGS2, pid];
    let mut data = vec![0u8; 256 * 1024];
    let mut length = data.len();
    // SAFETY: the buffer and its length match, and nothing new is set.
    let result = unsafe {
        sysctl(
            name.as_ptr(),
            3,
            data.as_mut_ptr(),
            &mut length,
            std::ptr::null(),
            0,
        )
    };
    if result != 0 || length < 4 {
        return None;
    }
    data.truncate(length);
    // The number of arguments, the program's path, then the arguments and the
    // environment, each ending with a NUL. The path can have extra NULs after it.
    let count = i32::from_ne_bytes([data[0], data[1], data[2], data[3]]).max(0) as usize;
    let mut items = data[4..].split(|&byte| byte == 0);
    let path = PathBuf::from(OsStr::from_bytes(items.next()?));
    let mut items = items.skip_while(|item| item.is_empty()).map(<[u8]>::to_vec);
    Some(Process {
        path,
        args: items.by_ref().take(count).collect(),
        env: items.filter(|item| !item.is_empty()).collect(),
    })
}

fn check(child: &mut Child) -> Result<Option<ExitStatus>> {
    child
        .try_wait()
        .map_err(|error| format!("Could not wait for the game: {error}"))
}

/// Shells use 128 plus the signal's number.
fn exit_code(status: ExitStatus) -> i32 {
    status
        .code()
        .or_else(|| status.signal().map(|signal| 128 + signal))
        .unwrap_or(1)
}
