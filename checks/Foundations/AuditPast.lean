import KRFPast
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.AncientFlow.KappaSolution.typeI,
    ``AncientKRF.lemma_3_2,
    ``AncientKRF.AncientFlow.onPast,
    ``AncientKRF.AncientFlow.KappaSolution.compact_positive,
    ``AncientKRF.AncientFlow.KappaSolution.lifted,
    ``AncientKRF.AncientFlow.IsTypeI.lifted
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.lemma_3_2
#print axioms AncientKRF.AncientFlow.onPast
#print axioms AncientKRF.AncientFlow.KappaSolution.compact_positive
#print axioms AncientKRF.AncientFlow.KappaSolution.lifted
#print axioms AncientKRF.AncientFlow.IsTypeI.lifted
#print axioms AncientKRF.AncientFlow.KappaSolution.typeI
