import Lean

/-! Evidence only. Start in the proof body of one fully qualified root.
Record its immediate calls separately. Below these calls traverse both
types and values, including opaque proof bodies and inductive rules.
This is different from listing all imports in the environment. -/
open Lean Elab Command

elab "#dispatch_reach " root:ident : command => do
  let env ← getEnv
  let n := root.getId
  let some (.thmInfo info) := env.find? n | throwError "not a theorem: {n}"
  let direct := info.value.getUsedConstantsAsSet.toList
  let mut queue : List Name := direct
  let mut used : NameSet := {}
  let mut basis : List String := []
  let mut hits : Array Json := #[]
  while !queue.isEmpty do
    let k := queue.head!
    queue := queue.tail!
    if used.contains k then continue
    used := used.insert k
    let some ci := env.find? k | throwError "dependency missing {k}"
    if ci.isUnsafe || ci.isPartial then throwError "non-total dependency {k}"
    if let .axiomInfo _ := ci then
      unless [`propext,`Classical.choice,`Quot.sound].contains k do
        throwError "unexpected axiom {k}"
      basis := k.toString :: basis
    if let some i := env.getModuleIdxFor? k then
      let owner := env.header.moduleNames[i.toNat]!
      if !([`Init,`Lean,`Std,`Lake].any fun pre => pre.isPrefixOf owner) then
        hits := hits.push (.arr #[toJson owner.toString,toJson k.toString])
    for dep in ci.getUsedConstantsAsSet do
      if !used.contains dep then queue := dep :: queue
  let report := Json.mkObj [("root",toJson n.toString),("direct",toJson (direct.map Name.toString)),
    ("dependencies",toJson used.toList.length),("basis",toJson basis),("project",.arr hits)]
  logInfo m!"D_REACH {report.compress}"
