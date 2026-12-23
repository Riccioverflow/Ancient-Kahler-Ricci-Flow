import KRFOrbit
import Lean.Util.CollectAxioms

/-! Fail if a public theorem in this release depends on an unapproved axiom. -/
open Lean
run_cmd do
  let names : Array Name := #[
    ``AncientKRF.Orbit.isometric,
    ``AncientKRF.Orbit.periodic,
    ``AncientKRF.AncientFlow.KappaSolution.peak_orbits,
    ``AncientKRF.Orbit.diff,
    ``AncientKRF.Orbit.fixed_deriv,
    ``AncientKRF.Orbit.fixed,
    ``AncientKRF.Orbit.linearization,
    ``AncientKRF.Orbit.free_line,
    ``AncientKRF.Orbit.angular_norm,
    ``AncientKRF.Orbit.angular_cov,
    ``AncientKRF.Orbit.loops,
    ``AncientKRF.Orbit.rotate,
    ``AncientKRF.Orbit.returns,
    ``AncientKRF.Orbit.axis,
    ``AncientKRF.Orbit.speed,
    ``AncientKRF.Orbit.distance,
    ``AncientKRF.Orbit.complete,
    ``AncientKRF.Orbit.escape
  ]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError "{n} uses {ax}"
    logInfo m!"{n}  {axs}"
  logInfo m!"PASS. Checked {names.size} public theorems."

#print axioms AncientKRF.Orbit.linearization
#print axioms AncientKRF.Orbit.isometric
#print axioms AncientKRF.Orbit.returns
#print axioms AncientKRF.Orbit.axis
#print axioms AncientKRF.Orbit.escape
#print axioms AncientKRF.Orbit.periodic
#print axioms AncientKRF.Orbit.distance
#print axioms AncientKRF.Orbit.angular_cov
#print axioms AncientKRF.Orbit.loops
#print axioms AncientKRF.AncientFlow.KappaSolution.peak_orbits
