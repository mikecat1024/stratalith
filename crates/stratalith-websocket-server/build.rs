use std::{env, path::PathBuf, process::Command};

fn main() {
    if env::var("CARGO_CFG_TARGET_OS").unwrap() != "linux" {
        return;
    }
    let source = "src/reactor/epoll.c";
    println!("cargo::rerun-if-changed={source}");
    println!("cargo::rerun-if-env-changed=CC");
    println!("cargo::rerun-if-env-changed=AR");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let object = out.join("epoll.o");
    // Use the target's system headers for the architecture-specific epoll_event ABI.
    let cc = env::var_os("CC").unwrap_or_else(|| "cc".into());
    let ar = env::var_os("AR").unwrap_or_else(|| "ar".into());
    assert!(
        Command::new(cc)
            .args(["-std=c11", "-fPIC", "-O2", "-c", source, "-o"])
            .arg(&object)
            .status()
            .expect("run C compiler")
            .success()
    );
    assert!(
        Command::new(ar)
            .arg("crs")
            .arg(out.join("libstratalith_epoll.a"))
            .arg(object)
            .status()
            .expect("run archiver")
            .success()
    );
    println!("cargo::rustc-link-search=native={}", out.display());
    println!("cargo::rustc-link-lib=static=stratalith_epoll");
}
