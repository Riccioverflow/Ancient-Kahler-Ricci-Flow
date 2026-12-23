import AncientKRF
import Lean.Util.CollectAxioms

/-!
# Audit of the whole import closure

Count constants in each local proof module, including private declarations
and auxiliary declarations. The same auxiliary theorem may be generated
in several modules. Check the original proof in each such module as well
as looking up its name in the joint environment.
-/

open Lean

set_option maxHeartbeats 140000000 in
run_cmd do
  let h := (← getEnv).header
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let localMod := fun (m : Name) =>
    m.toString.startsWith "KRF" || m.toString.startsWith "FullKRF."
  let mut names : NameSet := {}
  let mut shared : NameSet := {}
  for mod in h.moduleNames, data in h.moduleData do
    unless localMod mod do continue
    for name in data.constNames do
      if names.contains name then shared := shared.insert name
      names := names.insert name
  let mut modules : Nat := 0
  let mut entries : Nat := 0
  let mut bodies : Nat := 0
  for mod in h.moduleNames, data in h.moduleData do
    unless localMod mod do continue
    modules := modules + 1
    unless data.constants.size == data.constNames.size do
      throwError "Incomplete module data for {mod}"
    for name in data.constNames, info in data.constants do
      unless name == info.name do throwError "Mismatched name {name} in {mod}"
      if let .axiomInfo _ := info then throwError "Local axiom {name} in {mod}"
      let deps ← Lean.collectAxioms name
      for ax in deps do
        unless allowed.contains ax do throwError "{mod}: {name} depends on {ax}"
      if shared.contains name then
        let .thmInfo thm := info | throwError "Overlapping non-theorem {name}"
        let mut used : NameSet := {}
        for id in thm.type.getUsedConstants ++ thm.value.getUsedConstants do
          for ax in (← Lean.collectAxioms id) do
            unless allowed.contains ax do throwError "{mod}: {name} uses {ax} via {id}"
            used := used.insert ax
        unless used.size == deps.size && deps.all (fun a => used.contains a) do
          throwError "Axiom mismatch in the local proof of {name} from {mod}"
        bodies := bodies + 1
      entries := entries + 1
    logInfo m!"{mod}  {data.constNames.size} declarations"
  unless modules == 3188 && entries == 41151 && names.size == 41090 &&
        shared.size == 40 && bodies == 101 do
    throwError "Unexpected counts: {modules} modules, {entries} entries, {names.size} names, {shared.size} shared names, {bodies} shared proofs"
  logInfo m!"PASS {modules} modules, {entries} entries, {names.size} names, {shared.size} shared names, {bodies} shared proofs"
