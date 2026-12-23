import KRFRank.WeightSpace
import KRFRank.BinaryTrace

/-! # Real multiplicities and the trace at a critical point -/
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
set_option maxHeartbeats 320000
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


omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] [CompleteSpace E] in
theorem even_weightSpace (hk : IsKahler g J) (p : M) (a : ℝ) :
    Even (Module.finrank ℝ (weightSpace g p a)) := by
  let W := weightSpace g p a
  let L : TangentSpace I₁ p →ₗ[ℝ] TangentSpace I₁ p := J p
  have hL : ∀ v ∈ W, L v ∈ W := fun v hv => (show Weight g p v a from hv).rotate hk
  let A := L.restrict hL
  apply even_complex_dim A
  intro v
  exact Subtype.ext (hk.square p v)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
theorem weight_trace
    {e : Module.Basis (Fin Rk) ℝ (TangentSpace I₁ p)} {d : Fin Rk → ℝ}
    (he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight g p (e i) (d i)) :
    metricScalarAt g p = (Rk : ℝ)/2 - ∑ i, d i := by
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal _ e he]
  have hh (i) : ricciTensor g p (e i) (e i) = 1/2 - d i := by
    rw [← inner_ricciSharp,hd i,map_smul,smul_apply,smul_eq_mul,he,ite_eq_left rfl,mul_one]
  simp only [hh,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
theorem weight_trace_two (ha : a ≠ 0)
    {e : Module.Basis (Fin Rk) ℝ (TangentSpace I₁ p)} {d : Fin Rk → ℝ}
    (he : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight g p (e i) (d i)) (hw : ∀ i, d i = 0 ∨ d i = a) :
    metricScalarAt g p = (Rk : ℝ)/2 -
      ((Rk : ℝ) - Module.finrank ℝ (weightSpace g p 0)) * a := by
  let R : TangentSpace I₁ p →ₗ[ℝ] TangentSpace I₁ p :=
    { toFun := ricciSharp g p
      map_add' := map_add _
      map_smul' := map_smul _ }
  let L := (1/2:ℝ) • LinearMap.id - R
  have hW (v) : v ∈ weightSpace g p 0 ↔ L v = 0 := by
    change ricciSharp g p v = ((1/2:ℝ) - 0) • v ↔ (1/2:ℝ) • v - ricciSharp g p v = 0
    rw [sub_zero,sub_eq_zero,eq_comm]
  have hL (i) : L (e i) = d i • e i := by
    change (1/2:ℝ) • e i - ricciSharp g p (e i) = _
    rw [hd,← sub_smul,sub_sub_cancel]
  rw [weight_trace he hd,binary_trace e L _ hW ha d hL hw]

end AncientKRF.Soliton
end
