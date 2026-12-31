import Lean

/-! Evidence utility. Inspect the loaded environment and traverse proof
dependencies. This command is not used to prove an object-level claim. -/
open Lean Elab Command

elab "#dispatch_inventory" : command => do
  let env ← getEnv
  let mut queue : List Name := []
  let mut modules : Array Json := #[]
  for k in [:env.header.moduleNames.size] do
    let key := env.header.moduleNames[k]!
    if [`Init,`Lean,`Std,`Lake].any (fun n => n.isPrefixOf key) then continue
    let data := env.header.moduleData[k]!
    let name := key.toString
    let address ← liftIO <| Lean.findOLean key
    let parents := data.imports.map (fun imp => imp.module.toString)
    let mut roots : Array String := #[]
    let mut axioms : Array String := #[]
    for c in data.constants do
      if let .axiomInfo _ := c then axioms := axioms.push c.name.toString
      if let .thmInfo _ := c then
        if name.startsWith "D" || name.startsWith "EA" || name.startsWith "EB" ||
            name.startsWith "EC" then
          queue := c.name :: queue
          roots := roots.push c.name.toString
    modules := modules.push (Json.mkObj [("module",toJson name),("path",toJson address.toString),
      ("imports",toJson parents),("axioms",toJson axioms),("theorems",toJson roots)])
  let total := queue.length
  let mut used : NameSet := {}
  let mut basis : List Name := []
  while !queue.isEmpty do
    let n := queue.head!
    queue := queue.tail!
    if used.contains n then continue
    used := used.insert n
    let some decl := env.find? n | throwError "dispatch dependency missing {n}"
    if decl.isUnsafe || decl.isPartial then throwError "dispatch non-total dependency {n}"
    if let .axiomInfo _ := decl then
      unless [`propext,`Classical.choice,`Quot.sound].contains n do
        throwError "dispatch assumption {n}"
      basis := n :: basis
    for dep in decl.getUsedConstantsAsSet do
      if !used.contains dep then queue := dep :: queue
  let report := Json.mkObj [("proofs",toJson total),("dependencies",toJson used.toList.length),
    ("basis",toJson (basis.map Name.toString)),("modules",.arr modules)]
  logInfo m!"D_INVENTORY {report.compress}"
