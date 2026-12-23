import KRFAdvanced
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Blowups.on_window,
    ``AncientKRF.Blowups.solution,
    ``AncientKRF.Blowups.complete,
    ``AncientKRF.Blowups.bounded,
    ``AncientKRF.Blowups.inj,
    ``AncientKRF.Blowups.limit_scalar,
    ``AncientKRF.Blowups.compactness,
    ``AncientKRF.AncientFlow.KappaSolution.fixed_window,
    ``AncientKRF.NormalizedWindow.restrict,
    ``AncientKRF.AncientFlow.KappaSolution.common_sequence,
    ``AncientKRF.sectional_trace,
    ``AncientKRF.ricci_nonneg,
    ``AncientKRF.scalar_zero_iff_flat,
    ``AncientKRF.AncientFlow.metric_antitone,
    ``AncientKRF.AncientFlow.distance_antitone,
    ``AncientKRF.Blowups.scalar_of_convergence
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.AncientFlow.distance_antitone
#print axioms AncientKRF.Blowups.solution
#print axioms AncientKRF.Blowups.inj
#print axioms AncientKRF.AncientFlow.KappaSolution.fixed_window
#print axioms AncientKRF.AncientFlow.KappaSolution.common_sequence
