use isorust_overlay::{prepare, At, Mode, Rule};
use std::{env, fs, io, path::Path, process::Command};

fn launch(rules: &[Rule], root: &Path, expected: &str) -> io::Result<()> {
    let mut cmd = Command::new("/usr/bin/bwrap");
    cmd.args([
        "--unshare-all",
        "--die-with-parent",
        "--new-session",
        "--cap-drop",
        "ALL",
        "--ro-bind",
        "/usr",
        "/usr",
        "--symlink",
        "usr/lib",
        "/lib",
        "--symlink",
        "usr/lib",
        "/lib64",
        "--dev",
        "/dev",
    ]);
    for r in rules {
        let (source, dest) = match r.at {
            At::Parent => (root.join("parent"), "/area"),
            At::Protected => (root.join("child"), "/area/guard"),
        };
        let flag = match r.mode {
            Mode::ReadOnly => "--ro-bind",
            Mode::ReadWrite => "--bind",
        };
        cmd.arg(flag).arg(source).arg(dest);
    }
    let s = cmd
        .arg("--ro-bind")
        .arg(env::current_exe()?)
        .args([
            "/probe",
            "--remount-ro",
            "/",
            "--clearenv",
            "--",
            "/probe",
            expected,
        ])
        .status()?;
    if s.success() {
        Ok(())
    } else {
        Err(io::Error::other(format!("bubblewrap returned {s}")))
    }
}

fn main() -> io::Result<()> {
    let arg = env::args_os().nth(1).expect("empty fixture directory");
    if arg == "--readonly" || arg == "--reversed" {
        fs::write("/area/free", b"ok")?;
        if arg == "--readonly" {
            assert_eq!(fs::read("/area/guard/origin")?, b"child");
            assert_eq!(
                fs::write("/area/guard/marker", b"x").unwrap_err().kind(),
                io::ErrorKind::ReadOnlyFilesystem
            );
        } else {
            assert_eq!(fs::read("/area/guard/origin")?, b"parent");
            fs::write("/area/guard/marker", b"parent-write")?;
        }
        return Ok(());
    }
    let base = Path::new(&arg);
    assert!(fs::read_dir(base)?.next().is_none());
    fs::create_dir_all(base.join("parent/guard"))?;
    fs::create_dir(base.join("child"))?;
    fs::write(base.join("parent/guard/origin"), b"parent")?;
    fs::write(base.join("child/origin"), b"child")?;
    let mut pair = [
        Rule {
            at: At::Parent,
            mode: Mode::ReadWrite,
        },
        Rule {
            at: At::Protected,
            mode: Mode::ReadOnly,
        },
    ];
    let checked = prepare(&pair).expect("writable parent, protected child");
    launch(checked.rules(), base, "--readonly")?;
    assert_eq!(fs::read(base.join("parent/free"))?, b"ok");
    assert!(!base.join("child/marker").exists());
    pair.reverse();
    assert!(prepare(&pair).is_none());
    // An isolated fixture-only control: observe the kernel's order separately from admission.
    launch(&pair, base, "--reversed")?;
    assert_eq!(fs::read(base.join("parent/guard/marker"))?, b"parent-write");
    assert!(!base.join("child/marker").exists());
    println!("ordered: parent writable, child readable with EROFS on write; reversed: denied, isolated control exposed parent");
    Ok(())
}
