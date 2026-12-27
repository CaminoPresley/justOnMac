//! Builds the frame pacer (code/pacer.m) and the crash guard (code/guard.m) for
//! both Intel and Apple Silicon. The game runs as an Intel program, but they're
//! built for both, like Bridgeplay's overlay. The launcher includes them, and
//! saves them next to itself.

use std::env;
use std::path::PathBuf;
use std::process::Command;

fn main() {
    build(
        "pacer",
        &[
            "-framework",
            "CoreFoundation",
            "-framework",
            "CoreGraphics",
            "-framework",
            "QuartzCore",
            "-lobjc",
        ],
    );
    // Only needs what every program has.
    build("guard", &[]);
}

/// Builds code/`name`.m into `name`.dylib, for the launcher to include.
fn build(name: &str, libraries: &[&str]) {
    let source = format!("code/{name}.m");
    println!("cargo::rerun-if-changed={source}");
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo sets OUT_DIR"));
    // Warnings show, but don't fail the build: a newer Xcode can add some.
    let status = Command::new("/usr/bin/xcrun")
        .args(["clang", "-O2", "-Wall", "-dynamiclib"])
        .args([
            "-arch",
            "x86_64",
            "-arch",
            "arm64",
            "-mmacosx-version-min=12.0",
        ])
        .args(libraries)
        .arg("-o")
        .arg(out.join(name).with_extension("dylib"))
        .arg(source)
        .status()
        .expect("building this needs Xcode or its Command Line Tools");
    assert!(status.success(), "building code/{name}.m failed");
}
