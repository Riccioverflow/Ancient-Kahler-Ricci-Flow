import KRFStrong
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Strong.directional,
    ``AncientKRF.Harnack.Strong.scalar_lap,
    ``AncientKRF.AncientFlow.KappaSolution.peak_equality,
    ``AncientKRF.Harnack.Strong.end_heat,
    ``AncientKRF.Harnack.Strong.everywhere,
    ``AncientKRF.Harnack.Strong.equality_all,
    ``AncientKRF.Harnack.Strong.scalar_id,
    ``AncientKRF.Harnack.Strong.scalar_end_lap,
    ``AncientKRF.Harnack.Strong.propagate,
    ``AncientKRF.Harnack.Strong.time_zero_test,
    ``AncientKRF.Harnack.Strong.monotone_scalar,
    ``AncientKRF.Harnack.Strong.future_peak,
    ``AncientKRF.Harnack.Strong.zero_using_bundle
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.Strong.scalar_end_lap
#print axioms AncientKRF.Harnack.Strong.end_heat
#print axioms AncientKRF.Harnack.Strong.propagate
#print axioms AncientKRF.Harnack.Strong.future_peak
#print axioms AncientKRF.Harnack.Strong.everywhere
#print axioms AncientKRF.Harnack.Strong.equality_all
#print axioms AncientKRF.AncientFlow.KappaSolution.peak_equality
