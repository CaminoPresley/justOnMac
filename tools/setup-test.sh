#!/bin/bash
# Tries a first setup on a new Mac: installs Steam, runs justOnMac with the real
# Bridgeplay, then starts a stand-in for the game with justOnMac's launcher.
# Only GitHub Actions runs this, because it changes Steam and macOS's settings.
#
# There's no Steam account here, so Steam can't download the game. The stand-in
# is Ruffle, an open-source Flash player, because these Macs are virtual and
# Apple's DirectX, which the game needs, doesn't run on them. So this tests
# setup and starting, but not the game's own graphics.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

if [ "${GITHUB_ACTIONS:-}" != "true" ]; then
    echo "This changes Steam and macOS's settings, so only GitHub Actions can run it." >&2
    exit 1
fi

RUFFLE="https://github.com/ruffle-rs/ruffle/releases/download/nightly-2026-12-29/ruffle-nightly-2026_12_29-windows-x86_64.zip"
MOVIE="https://raw.githubusercontent.com/ruffle-rs/ruffle/nightly-2026-12-29/tests/tests/swfs/visual/blend_modes/add/test.swf"
support="$HOME/Library/Application Support"
steam="$support/Steam"
tools="$steam/compatibilitytools.d"
results="$PWD/tools/results"
work="$(mktemp -d)"
mkdir -p "$results"

picture() { screencapture -x "$results/$1.png" || true; }

# Waits up to $1 seconds for the rest of the arguments to succeed.
wait_for() {
    local seconds="$1"
    shift
    for ((i = 0; i < seconds; i++)); do
        if "$@"; then return 0; fi
        sleep 1
    done
    echo "Gave up after $seconds seconds: $*" >&2
    picture "gave-up"
    return 1
}

# Until someone signs in, Steam ignores every request to close, so justOnMac
# can't close it here. Forcing it is fine on a Mac that is only used for this.
steam_closed() { ! pgrep -x steam_osx > /dev/null; }
close_steam() {
    pkill -KILL -x steam_osx
    wait_for 60 steam_closed
}

echo "== Installing Steam"
curl -fsSL -o "$work/steam.dmg" "https://cdn.akamai.steamstatic.com/client/installer/steam.dmg"
curl -fsSL -o "$work/ruffle.zip" "$RUFFLE"
curl -fsSL -o "$work/test.swf" "$MOVIE"
hdiutil attach -nobrowse -readonly -mountpoint "$work/steam" "$work/steam.dmg" \
    < <(yes 2> /dev/null) > /dev/null
ditto "$work/steam/Steam.app" /Applications/Steam.app
hdiutil detach -quiet "$work/steam"
ditto -x -k "$work/ruffle.zip" "$work/ruffle"

# Steam downloads the rest of itself the first time.
open /Applications/Steam.app
wait_for 300 test -d "$steam/Steam.AppBundle/Steam/Contents/MacOS"
wait_for 300 test -f "$steam/config/config.vdf"
sleep 10
picture "1-steam"
close_steam

echo "== Adding the stand-in, as if Steam had installed the game"
game="$steam/steamapps/common/Just Cause 3"
mkdir -p "$game"
cp "$work/ruffle/ruffle.exe" "$game/JustCause3.exe"
cp "$work/test.swf" "$game/test.swf"
cat > "$steam/steamapps/appmanifest_225540.acf" <<'ACF'
"AppState"
{
	"appid"		"225540"
	"StateFlags"		"4"
	"installdir"		"Just Cause 3"
	"buildid"		"1"
}
ACF

echo "== Giving Bridgeplay permission to change apps, as a user would in Settings"
for database in "/Library/Application Support/com.apple.TCC/TCC.db" "$support/com.apple.TCC/TCC.db"; do
    sudo sqlite3 "$database" "INSERT OR REPLACE INTO access
        (service, client, client_type, auth_value, auth_reason, auth_version,
         indirect_object_identifier, flags)
        VALUES ('kTCCServiceSystemPolicyAppBundles', 'com.bridgeplay.Bridgeplay',
                0, 2, 4, 1, 'UNUSED', 0);"
done
# These Macs allow the changes even without that permission, so lock a folder until
# setup asks for it. Bridgeplay gives the same message for both.
locked="/Applications/Steam.app/Contents/MacOS"
chflags uchg "$locked"
# Setup asks Bridgeplay for English messages, whatever language it's set to.
defaults write com.bridgeplay.Bridgeplay AppleLanguages -array it
allow_when_asked() {
    if [ -e "$work/asked" ] && [ ! -e "$work/allowed" ]; then
        picture "permission"
        chflags nouchg "$locked"
        touch "$work/allowed"
    fi
}

echo "== Running setup"
mkdir -p "$HOME/justOnMac"
cp run/justOnMac "$HOME/justOnMac/"
just="$HOME/justOnMac/justOnMac"
chmod +x "$just"
# Setup only accepts approval from a real terminal, so expect provides one.
cat > "$work/setup.exp" <<'EXPECT'
set timeout 1200
spawn [lindex $argv 0]
expect {
    "Type y and press Return to continue: " { send "y\r" }
    eof { exit 2 }
}
expect {
    "macOS needs your permission" { exec touch [lindex $argv 1]; exp_continue }
    eof {}
    timeout { exit 3 }
}
exit [lindex [wait] 3]
EXPECT
expect "$work/setup.exp" "$just" "$work/asked" > "$results/setup.txt" 2>&1 &
setup=$!
while kill -0 "$setup" 2> /dev/null; do
    allow_when_asked
    sleep 1
done
status=0
wait "$setup" || status=$?
cat "$results/setup.txt"
if [ "$status" != 0 ]; then
    echo "Setup didn't finish. What it left:" >&2
    grep -A 12 CompatToolMapping "$steam/config/config.vdf" || true
    cat "$support/bridgeplay/tools" || true
    ls "$tools" || true
    exit 1
fi

if [ ! -e "$work/allowed" ]; then
    echo "Setup never asked for permission to change Steam." >&2
    exit 1
fi
if grep -q "Controllo di Steam" "$results/setup.txt"; then
    echo "Bridgeplay's messages weren't in English." >&2
    exit 1
fi

echo "== Running it again, which has nothing left to do"
"$just" < /dev/null | tee "$results/again.txt"
grep -qF "Everything is already set up" "$results/again.txt"

echo "== Opening Steam"
open /Applications/Steam.app
wait_for 120 pgrep -x steam_osx
added() { ls "$tools"/bridgeplay-proton-*/run > /dev/null 2>&1; }
wait_for 120 added
sleep 30
picture "2-steam-with-bridgeplay"
cp "$support/bridgeplay/logs/"*.log "$support/bridgeplay/"*.log "$results/" 2>/dev/null || true
# After a Steam update that Bridgeplay doesn't support yet, its files can all be
# there, but Steam's Play button won't work.
if ! grep -rhqsE "install_thread: ready, ([0-9]+)/\\1 hooks installed" "$support/bridgeplay" --include=*.log; then
    echo "Bridgeplay didn't fully load into this version of Steam." >&2
    grep -rhsE "hooks|signatures" "$support/bridgeplay" --include=*.log | tail -n 20
    exit 1
fi

echo "== Starting the stand-in with justOnMac's launcher"
data="$steam/steamapps/compatdata/225540"
mkdir -p "$data"
cd "$game"
# Steam sets these when it starts a game. The client's folder is the one that has
# steamclient.dylib in it.
client="$steam/Steam.AppBundle/Steam/Contents/MacOS"
test -f "$client/steamclient.dylib"
env STEAM_COMPAT_DATA_PATH="$data" STEAM_COMPAT_CLIENT_INSTALL_PATH="$client" \
    STEAM_COMPAT_INSTALL_PATH="$game" STEAM_COMPAT_APP_ID=225540 \
    SteamAppId=225540 SteamGameId=225540 \
    "$tools/justonmac-proton/run" waitforexitandrun "$game/JustCause3.exe" \
    --graphics vulkan --no-gui test.swf > "$results/game.txt" 2>&1 &
launcher=$!
# Ruffle logs these when it has set up its graphics, then opened the movie.
logged() {
    grep -rqs "$1" "$results/game.txt" "$data" "$support/bridgeplay" --include=*.log --include=*.txt
}
status=0
wait_for 240 logged "Using graphics API vulkan" || status=1
[ "$status" = 1 ] || wait_for 60 logged "Loaded SWF version" || status=1
# It has to keep running, not crash as soon as it draws.
# Its window stays blank here, because these Macs need a graphics setting that
# this doesn't change, so this only checks that it runs.
sleep 15
picture "3-game"
if ! pgrep -f "JustCause3.exe --graphics" > /dev/null; then
    echo "The stand-in closed by itself." >&2
    status=1
fi

echo "== Stopping it, as Steam's Stop button does"
kill -TERM "$launcher" 2> /dev/null || true
stopped() { ! kill -0 "$launcher" 2> /dev/null && ! pgrep -f "JustCause3.exe --graphics" > /dev/null; }
wait_for 60 stopped || status=1
find "$support/bridgeplay" "$data" -name "*.log" -size -2M -exec cp {} "$results/" \; 2>/dev/null || true
cat "$data/justonmac-launch.log" || true
tail -n 40 "$results/game.txt"
exit "$status"
