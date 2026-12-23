import KRFLocal.Unit

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Local
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}

variable [SigmaCompactSpace M] {a t K : ℝ} {ρ : ℝ → M → ℝ}

theorem continuous_tests (h : EternalKappaSolution S J κ) (hr : Exhaustion S ρ K a t) :
    ContinuousTests h ρ a t := by
  refine ⟨?_,past h hr⟩
  intro ε L R p hp
  obtain ⟨V,hV⟩ := basis_near (S.metric p.1) p.2
  refine ⟨basisMap V,continuous_snd.continuousAt.eventually hV,?_⟩
  intro y hy
  let X := (ℝ × M) × (E × E × ℝ)
  let s : X → ℝ := fun q => q.1.1
  let x : X → M := fun q => q.1.2
  have hs : Continuous s := continuous_fst.comp continuous_fst
  have hx : Continuous x := continuous_snd.comp continuous_fst
  have hi : Function.Injective (basisMap V (x (p,y))) := hV.self_of_nhds.1
  have hw := unit_slot h hs hx V (z := (p,y)) (u := fun q => q.2.1)
    (continuous_fst.comp continuous_snd).continuousAt hi hy.1 a
  have hv := unit_slot h hs hx V (z := (p,y)) (u := fun q => q.2.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt hi hy.2.1 a
  have hc : ContinuousAt (fun q : X => q.2.2.2) (p,y) := by fun_prop
  exact perturbed_at h hs hx hp.1 hw (hv.smul hc) (hr.cont p hp) ε L

/-- The chart and coefficient arguments hold for the actual complete solution.
Only a scalar exhaustion remains as an extra input. -/
theorem of_exhaustion [NeZero (Module.finrank ℝ E)] {p : M}
    (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (hr : Exhaustion S ρ K a t) (ht : a < t) (x : M) (w v : TangentSpace I x) :
    0 ≤ (blocks S (clock a t) (h.kahler t) x).pair (J x) w v :=
  preservation h hp hr (continuous_tests h hr) t ⟨ht,le_rfl⟩ x w v

end Harnack.Local
end AncientKRF
