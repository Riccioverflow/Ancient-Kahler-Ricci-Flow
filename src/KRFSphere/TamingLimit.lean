import KRFSphere.GraphArea

/-! # Simultaneous deformation for all sufficiently close members of a sequence -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

open Complex
variable {p : ℂ →L[ℝ] F} {K : Operator F} {J : StructureMap F}

open DifferentialGeometry.Analysis.Calculus.MapConvergence
variable [FiniteDimensional ℝ F] {S : ℕ → StructureMap F}

variable {S' : ℕ → StructureMap F}

/-- The index threshold is independent of the choice of taming pairings.
There is no uniform ellipticity assumption on the latter. -/
theorem eventually_tamed_graph
    (hn : MapCInfConvergenceOnCompacts (tube F) S (fun _ => standard))
    (hs : MapCInfConvergenceOnCompacts (tube F) S' (fun _ => standard))
    (hn' : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (S i) (tube F))
    (hs' : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (S' i) (tube F))
    (hnj : ∀ᶠ i in atTop, ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ a, S i (z,y) (S i (z,y) a) = -a)
    (hsj : ∀ᶠ i in atTop, ∀ z y, ‖z‖ ≤ 4 → ‖y‖ ≤ 1 → ∀ a, S' i (z,y) (S' i (z,y) a) = -a)
    (ho : ∀ᶠ i in atTop, Overlap (S i) (S' i)) :
    ∀ᶠ i in atTop, ∀ Ω Ω', Taming (S i) Ω → Taming (S' i) Ω' →
      ∃ X : Graph F, (∀ z, ‖z‖ ≤ 4 → 0 < area Ω (input X.u z)) ∧
        (∀ z, ‖z‖ ≤ 4 → 0 < area Ω' (input X.v z)) := by
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  filter_upwards [eventually_patch hn hn' hnj,eventually_patch hs hs' hsj,ho]
    with i h₁ h₂ he _ _ a b using tamed_graph h₁ h₂ he a b

end AncientKRF.Sphere.Dolbeault
end
