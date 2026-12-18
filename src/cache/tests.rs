use super::*;

#[test]
fn concurrent_readers_only_restore_a_published_complete_bundle() -> io::Result<()> {
    let mut serial = 0;
    let root = loop {
        let dir = env::temp_dir().join(format!(
            "isorust-cache-test-{}-{serial}",
            std::process::id()
        ));
        match fs::create_dir(&dir) {
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => serial += 1,
            result => {
                result?;
                break dir;
            }
        }
    };
    struct Cleanup(PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(root.clone());
    let key = sha256(b"test SDK unit");
    let publisher = Entry::lock(&root, &key)?;
    let competing = fs::File::open(publisher.dir.with_extension("lock"))?;
    assert!(matches!(
        competing.try_lock_shared(),
        Err(fs::TryLockError::WouldBlock)
    ));

    let stage = publisher.dir.with_extension("partial");
    fs::create_dir(&stage)?;
    fs::write(stage.join("object.olean"), b"unfinished")?;
    let dest = root.join("consumer");
    assert!(!publisher.restore(&key, &dest)?);
    fs::write(dest.with_extension("olean.server"), b"stale")?;

    std::thread::scope(|scope| -> io::Result<()> {
        let reader =
            scope.spawn(|| -> io::Result<bool> { Entry::lock(&root, &key)?.restore(&key, &dest) });
        let bundle = Objects(vec![
            ("olean", b"checked".to_vec()),
            ("ir", b"sidecar".to_vec()),
        ]);
        publisher.publish(&bundle, &bundle.receipt(&key))?;
        drop(publisher);
        assert!(reader.join().unwrap()?);
        Ok(())
    })?;
    assert!(matches(&dest, &key));
    assert_eq!(fs::read(dest.with_extension("ir"))?, b"sidecar");
    assert!(!dest.with_extension("olean.server").exists());
    assert!(!stage.exists());
    Ok(())
}
