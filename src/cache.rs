//! Verified copies of embedded SDK objects. Downstream objects stay in their OUT_DIR.
use super::{bad, sha256};
use std::{
    env, fs, io,
    path::{Path, PathBuf},
};

pub(super) const EXTENSIONS: [&str; 4] = ["olean", "olean.private", "olean.server", "ir"];
const FORMAT: &str = "sdk-v1";

pub(crate) struct LibraryCache {
    root: Option<PathBuf>,
    pub identity: String,
}

impl LibraryCache {
    pub fn new(lean: &Path) -> io::Result<Self> {
        let root = match env::var_os("ISORUST_CACHE_DIR") {
            Some(p) => (!p.is_empty()).then(|| PathBuf::from(p)),
            None => env::var_os("XDG_CACHE_HOME")
                .map(PathBuf::from)
                .filter(|p| p.is_absolute())
                .or_else(|| env::var_os("HOME").map(|p| PathBuf::from(p).join(".cache")))
                .map(|p| p.join("isorust")),
        };
        let prefix = lean
            .parent()
            .and_then(Path::parent)
            .ok_or_else(|| bad("invalid Lean installation path"))?;
        let identity = format!(
            "{FORMAT}\n{}\n{}\n{}\n{}",
            sha256(fs::canonicalize(prefix)?.as_os_str().as_encoded_bytes()),
            sha256(fs::canonicalize(lean)?.as_os_str().as_encoded_bytes()),
            sha256(include_bytes!("cache.rs")),
            sha256(include_bytes!("../fingerprint/src/lib.rs")),
        );
        Ok(Self { root, identity })
    }

    pub fn entry(&self, key: &str) -> Option<Entry> {
        Entry::lock(self.root.as_ref()?, key).ok()
    }
}

pub(crate) struct Objects(Vec<(&'static str, Vec<u8>)>);

impl Objects {
    pub fn read(stem: &Path) -> io::Result<Self> {
        let mut files = Vec::new();
        for ext in EXTENSIONS {
            match fs::read(stem.with_extension(ext)) {
                Ok(bytes) => files.push((ext, bytes)),
                Err(e) if ext != "olean" && e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(e),
            }
        }
        Ok(Self(files))
    }

    pub fn receipt(&self, key: &str) -> String {
        let mut state = key.to_owned();
        for (ext, bytes) in &self.0 {
            state.push_str(&format!("\n{ext} {}", sha256(bytes)));
        }
        state
    }

    fn write(&self, stem: &Path) -> io::Result<()> {
        for (ext, bytes) in &self.0 {
            fs::write(stem.with_extension(ext), bytes)?;
        }
        Ok(())
    }
}

pub(crate) fn clear(stem: &Path) -> io::Result<()> {
    for ext in EXTENSIONS {
        match fs::remove_file(stem.with_extension(ext)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            result => result?,
        }
    }
    Ok(())
}

pub(crate) fn matches(stem: &Path, key: &str) -> bool {
    let Ok(expected) = fs::read_to_string(stem.with_extension("receipt")) else {
        return false;
    };
    Objects::read(stem).is_ok_and(|objects| objects.receipt(key) == expected)
}

pub(crate) struct Entry {
    dir: PathBuf,
    _lock: fs::File,
}

impl Entry {
    fn lock(root: &Path, key: &str) -> io::Result<Self> {
        let bucket = root.join(FORMAT).join(&key[..2]);
        let mut dirs = fs::DirBuilder::new();
        dirs.recursive(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            dirs.mode(0o700);
        }
        dirs.create(&bucket)?;
        let dir = bucket.join(key);
        let lock = fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(dir.with_extension("lock"))?;
        lock.lock()?;
        Ok(Self { dir, _lock: lock })
    }

    fn load(&self, key: &str) -> io::Result<(Objects, String)> {
        for entry in fs::read_dir(&self.dir)? {
            let entry = entry?;
            let name = entry.file_name();
            let ext = name.to_str().and_then(|s| s.strip_prefix("object."));
            if !entry.file_type()?.is_file()
                || !ext.is_some_and(|e| e == "receipt" || EXTENSIONS.contains(&e))
            {
                return Err(bad("unexpected SDK cache file"));
            }
        }
        let stem = self.dir.join("object");
        let expected = fs::read_to_string(stem.with_extension("receipt"))?;
        let objects = Objects::read(&stem)?;
        if objects.receipt(key) != expected {
            return Err(bad("SDK object inventory or checksum changed"));
        }
        Ok((objects, expected))
    }

    // Read and hash the exact bytes that are installed. No writable consumer shares an inode.
    pub fn restore(&self, key: &str, stem: &Path) -> io::Result<bool> {
        let Ok((objects, receipt)) = self.load(key) else {
            return Ok(false);
        };
        clear(stem)?;
        objects.write(stem)?;
        super::changed(&stem.with_extension("receipt"), receipt.as_bytes())?;
        Ok(true)
    }

    pub fn publish(&self, objects: &Objects, receipt: &str) -> io::Result<()> {
        // The sibling lock covers staging, replacement of an invalid entry and readers.
        let stage = self.dir.with_extension("partial");
        if stage.exists() {
            fs::remove_dir_all(&stage)?;
        }
        fs::create_dir(&stage)?;
        let stem = stage.join("object");
        objects.write(&stem)?;
        fs::write(stem.with_extension("receipt"), receipt)?;
        if self.dir.exists() {
            fs::remove_dir_all(&self.dir)?;
        }
        fs::rename(stage, &self.dir)
    }
}

#[cfg(test)]
mod tests;
