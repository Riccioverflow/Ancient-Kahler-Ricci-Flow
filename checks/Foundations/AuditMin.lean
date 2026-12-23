import KRFMin
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Harnack.Minimum.Positive.gain,
    ``AncientKRF.Harnack.Minimum.limit_gain,
    ``AncientKRF.Harnack.Minimum.Positive.super,
    ``AncientKRF.Harnack.Minimum.jet,
    ``AncientKRF.Harnack.Minimum.scalar_jet,
    ``AncientKRF.Harnack.Minimum.origin_term,
    ``AncientKRF.Harnack.Minimum.Positive.least_jet,
    ``AncientKRF.Harnack.Minimum.Positive.joint,
    ``AncientKRF.Harnack.Minimum.norm_term,
    ``AncientKRF.Harnack.Minimum.Positive.smooth,
    ``AncientKRF.Harnack.Minimum.Positive.invertible,
    ``AncientKRF.Harnack.Minimum.Positive.stationary,
    ``AncientKRF.Harnack.Minimum.Positive.complete,
    ``AncientKRF.Harnack.Minimum.Positive.minimum,
    ``AncientKRF.Harnack.Minimum.Positive.peak
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Harnack.Minimum.Positive.super
#print axioms AncientKRF.Harnack.Minimum.Positive.gain
#print axioms AncientKRF.Harnack.Minimum.Positive.joint
#print axioms AncientKRF.Harnack.Minimum.Positive.smooth
#print axioms AncientKRF.Harnack.Minimum.Positive.minimum
#print axioms AncientKRF.Harnack.Minimum.Positive.complete
#print axioms AncientKRF.Harnack.Minimum.Positive.peak
