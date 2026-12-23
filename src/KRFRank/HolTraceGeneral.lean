import KRFRank.UnitFrame
import KRFRank.QuarticTrace
import KRFRank.HolSpaceForm
import KRFRank.HolFrame

/-! # Traces of bisectional curvatures in an arbitrary orthonormal frame -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem parseval_frame (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (z : TangentSpace I x) : ∑ i, g.inner x (e i) z ^ 2 = g.inner x z z := by
  conv_rhs => arg 1; rw [← orth_coordinates e he z]
  simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,pow_two]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem space_bisec (hk : IsKahler g J) (c : ℝ) (x : M) (z w : TangentSpace I x) :
    bisec (complexSpaceTensor g J c x) (J x) z w =
      c/2 * (g.inner x z z * g.inner x w w + g.inner x w z ^ 2 + g.inner x w (J x z) ^ 2) := by
  have hf : g.inner x z (J x w) = -g.inner x w (J x z) := by
    have h := hk.orthogonal x w (J x z)
    rw [hk.square,map_neg,g.symm x (J x w) z] at h
    linarith only [h]
  simp only [bisec,complexSpaceTensor,hk.orthogonal,hk.square,map_neg,
    g.symm x z w,g.symm x (J x z) w,hf]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem space_trace (hk : IsKahler g J) (c : ℝ)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (u : TangentSpace I x) :
    ∑ i, bisec (complexSpaceTensor g J c x) (J x) u (e i) =
      c/2 * ((Rk:ℝ)+2) * g.inner x u u := by
  simp only [space_bisec hk,he,ite_true,mul_one,← Finset.mul_sum,Finset.sum_add_distrib,
    parseval_frame he,hk.orthogonal,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem bisectional_trace (hk : IsKahler g J)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (z : TangentSpace I x) :
    ∑ i, bisec (paperRm g x) (J x) z (e i) = 2 * ricciTensor g x z z := by
  have hj (i j) : g.inner x (J x (e i)) (J x (e j)) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (he i j)
  have ha := sectional_trace g x z e he
  have hb := sectional_trace g x z (fun i => J x (e i)) hj
  rw [metricRicciAt_apply_eq_ricciTensor] at ha hb
  simp only [(hk.identities x).b_sectional,Finset.sum_add_distrib,ha,hb,two_mul]

end AncientKRF.TwoPlanes
end
