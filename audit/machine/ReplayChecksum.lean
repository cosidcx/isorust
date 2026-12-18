import LeanChecker

#eval show IO Unit from do
  Lean.initSearchPath (← Lean.findSysroot)
  let some name ← IO.getEnv "ISORUST_REPLAY_MODULE"
    | throw (IO.userError "missing module to replay")
  replayFromImports name.toName
