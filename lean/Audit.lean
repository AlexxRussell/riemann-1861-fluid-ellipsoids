import Lean

/-!
A read-only companion executable, always run after proof checking.
It reads the kernel declarations in the rebuilt modules. No proof imports this file.

The graph starts from every declaration in the supplied modules, including
private and compiler-generated constants. It traverses the bodies and types
of imported declarations without consulting the exported axiom cache.
-/
open Lean

def main (names : List String) : IO Unit := do
  if names.isEmpty then throw <| IO.userError "Supply a rebuilt module"
  initSearchPath (← findSysroot)
  let imports := names.toArray.map (fun s => ({module := s.toName} : Import))
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false)
  let mut project : NameSet := {}
  for name in names do
    let some idx := env.getModuleIdx? name.toName
      | throw <| IO.userError s!"Missing {name}"
    let md := env.header.moduleData[idx.toNat]!
    if md.constNames.isEmpty then throw <| IO.userError "Missing declarations"
    IO.println s!"MODULE\t{name}\t{md.constNames.size}"
    for n in md.constNames do
      project := project.insert n
  let mut todo := project.toArray
  let mut seen : Std.HashSet Name := {}
  let mut used : NameSet := {}
  for n in todo do seen := seen.insert n
  for _ in [:1000000] do
    let some n := todo.back? | break
    todo := todo.pop
    let some ci := env.checked.get.find? n
      | throw <| IO.userError s!"Missing kernel declaration {n}"
    if let .axiomInfo _ := ci then
      used := used.insert n
    let deps := ci.getUsedConstantsAsSet.toArray
    if project.contains n then
      if ci.isUnsafe then throw <| IO.userError s!"Unsafe local declaration {n}"
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {n}"
      let label := if ci.isTheorem then "THEOREM" else "DECL"
      let edges := (deps.filter project.contains).qsort Name.lt
      IO.println (String.intercalate "\t" ([label, toString n] ++ edges.toList.map toString))
    for dep in deps do
      unless seen.contains dep do
        seen := seen.insert dep
        todo := todo.push dep
  unless todo.isEmpty do throw <| IO.userError "Graph traversal limit"
  for ax in used do
    unless #["propext".toName, "Quot.sound".toName, "Classical.choice".toName].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax}"
  IO.println s!"VISITED\t{seen.size}"
  IO.println (String.intercalate "\t" ("AXIOMS" :: (used.toArray.qsort Name.lt).toList.map toString))
  IO.println "END"
