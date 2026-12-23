import KRFSphere.CompactMap
import KRFSphere.RestrictArea

/-! # Compact complex sources and exact positive forms on the target -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.DifferentialForm (exteriorDerivative pullback exteriorDerivative_pullback pullback_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF.Sphere
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
local notation "N" => Module.finrank ℝ E


variable [I.Boundaryless] [SigmaCompactSpace M] [CompactSpace M]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] {q : SmoothRiemannianMetric 𝓘(ℝ,D) Y} {B : TangentJ 𝓘(ℝ,D) Y}
  {ρ : Y → ℝ} {f : M → Y}


omit [T2Space Y] [FiniteDimensional ℝ D] in
theorem Dolbeault.Exact.derivative_zero (h : Dolbeault.Exact q B)
    (hb : ∀ y v, B y (B y v) = -v) (hk : IsKahler g J)
    (hf : ContMDiff I 𝓘(ℝ,D) ∞ f)
    (hj : ∀ x v, mfderiv I 𝓘(ℝ,D) f x (J x v) = B (f x) (mfderiv I 𝓘(ℝ,D) f x v))
    (x : M) : mfderiv I 𝓘(ℝ,D) f x = 0 := by
  obtain ⟨α,hα⟩ := h
  let β := pullback f hf α
  have pos (y : M) (v : TangentSpace I y) (hv : mfderiv I 𝓘(ℝ,D) f y v ≠ 0) :
      0 < exteriorDerivative β y ![v,J y v] := by
    unfold β
    rw [← exteriorDerivative_pullback,pullback_apply]
    change 0 < exteriorDerivative α (f y) (fun i => mfderiv I 𝓘(ℝ,D) f y (![v,J y v] i))
    rw [show (fun i => mfderiv I 𝓘(ℝ,D) f y (![v,J y v] i)) =
      ![mfderiv I 𝓘(ℝ,D) f y v,mfderiv I 𝓘(ℝ,D) f y (J y v)] by funext i; fin_cases i <;> rfl,
      hα,hj]
    apply q.pos
    intro he
    have h₁ := hb _ (mfderiv I 𝓘(ℝ,D) f y v)
    rw [he,map_zero,eq_neg_iff_add_eq_zero,zero_add] at h₁
    exact hv h₁
  have hn (y : M) (v : TangentSpace I y) : 0 ≤ exteriorDerivative β y ![v,J y v] := by
    by_cases hv : mfderiv I 𝓘(ℝ,D) f y v = 0
    · unfold β
      rw [← exteriorDerivative_pullback,pullback_apply]
      change 0 ≤ exteriorDerivative α (f y) (fun i => mfderiv I 𝓘(ℝ,D) f y (![v,J y v] i))
      exact le_of_eq ((exteriorDerivative α (f y)).map_coord_zero (0 : Fin 2) hv).symm
    exact (pos y v hv).le
  apply ContinuousLinearMap.coe_injective
  apply (smoothOrthoFrameBasis g x).ext
  intro i
  change mfderiv I 𝓘(ℝ,D) f x (smoothOrthoFrameBasis g x i) = 0
  by_contra hv
  exact (pos _ _ hv).ne' (exact_trace_zero hk β hn x i)

end AncientKRF.Sphere
end
