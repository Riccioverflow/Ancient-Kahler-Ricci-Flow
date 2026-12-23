import KRFRank.WeightSpace

/-! # Critical weights at a global return time -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}



omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem WeightBound.periodic (hm : WeightBound g r)
    (hs : gradientRicciSoliton g f 1) (hr : 0 < r)
    (hA : (action hk f (2*Real.pi/r) : M → M) = id) (hp : gradFun g f p = 0)
    {u : TangentSpace I₁ p} (hu : g.inner p u u = 1) (hw : Weight g p u a) (ha : a ≠ 0) :
    |a| = r := by
  have ht : spin (E := E) hk f p (2*Real.pi/r) u = (u:E) := by
    change (mfderiv I₁ I₁ (action hk f (2*Real.pi/r)) p u : E) = _
    rw [hA,mfderiv_id]
    rfl
  refine le_antisymm (hm _ _ _ (unit_nonzero hu) hw) (speed_bound hr ha ?_)
  by_contra he
  exact zero_ne_one ((hw.orthogonal_return hs hp (v := u) ht he).symm.trans hu)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] [T2Space M] in
theorem critical_scalar (hn : hamiltonNormalized g f 1) (hp : gradFun g f p = 0) :
    metricScalarAt g p = f p := by
  have h := hn p
  change metricScalarAt g p + g.inner p (gradFun g f p) (gradFun g f p) = 1 * f p at h
  rw [hp,map_zero,add_zero,one_mul] at h
  exact h


omit [ConnectedSpace M] in
theorem WeightBound.periodic_sign (hm : WeightBound g r)
    (hs : gradientRicciSoliton g f 1) (hr : 0 < r)
    (hA : (action hk f (2*Real.pi/r) : M → M) = id) (hp : gradFun g f p = 0)
    {u : TangentSpace I₁ p} (hu : g.inner p u u = 1) (hw : Weight g p u a) :
    ((∀ z, f p ≤ f z) → a = 0 ∨ a = r) ∧ ((∀ z, f z ≤ f p) → a = 0 ∨ a = -r) := by
  by_cases ha : a = 0
  · exact ⟨fun _ => Or.inl ha,fun _ => Or.inl ha⟩
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  have he := hm.periodic hs hr hA hp hu hw ha
  have hd := hw.return_sign hu hc hs hp hr he (fixed_mem (action_fixed hk hp _))
  exact ⟨fun hl => Or.inr (hd.1 fun y _ => hl y),fun hl => Or.inr (hd.2 fun y _ => hl y)⟩

end AncientKRF.Soliton
end
