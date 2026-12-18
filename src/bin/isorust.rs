use std::{env, path::Path, process::ExitCode};

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let Some((action, paths)) = args.split_first() else {
        return usage();
    };
    let result = match (action.to_str(), paths) {
        (Some("check"), [source, out] | [source, out, _]) => isorust_build::check(
            Path::new(source),
            paths.get(2).map(Path::new),
            Path::new(out),
        )
        .map(|r| {
            format!(
                "source {}\nchecked {}\nreused {}\n",
                r.source_hash,
                r.checked.join(","),
                r.reused.join(",")
            )
        }),
        (Some("proof-check"), [source, contract, location]) => {
            eprintln!("IsoRust edit check: contract elaboration and registered claims against the prepared Rust source. Full replay, release checks and publication require the Cargo gate.");
            isorust_build::proof_check(Path::new(source), Path::new(contract), Path::new(location))
        }
        (Some("proof-path"), [source, location]) => {
            isorust_build::proof_path(Path::new(source), Path::new(location))
                .map(|p| format!("{}\n", p.display()))
        }
        _ => return usage(),
    };
    match result {
        Ok(output) => {
            print!("{output}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

fn usage() -> ExitCode {
    eprintln!("usage: isorust check SOURCE OUTPUT [PROPOSAL]\n       isorust proof-check SOURCE CONTRACT CONTEXT\n       isorust proof-path SOURCE CONTEXT\nCONTEXT: Cargo target profile directory, variant .path file, or explicit gate output");
    ExitCode::from(2)
}
