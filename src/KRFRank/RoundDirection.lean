import KRFRank.ThreeSlots
import KRFRank.HolUpperRigid

/-! # Positive maximum of the holomorphic sectional curvature and rotation of its maximizing direction -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "T" => paperRm g x
local notation "j" => J x

theorem MaxLine.positive_ricci (h : MaxLine g J u c) (hp : 0 < ricciTensor g x u u) :
    0 < c := by
  by_contra! hc
  have hz (v : TangentSpace I x) : bisec T j v v = 0 :=
    le_antisymm ((hol_homogeneous h.kahler h.bound v).trans
      (mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _))) (h.bk v v)
  have hb (v : TangentSpace I x) : bisec T j u v = 0 := by
    have ht := (h.kahler.identities x).hol_average u v
    rw [hz,hz,hz,hz,hz,hz] at ht
    linarith only [ht]
  obtain ⟨e,_,he,_⟩ := through_unit h.unit
  have hr := bisectional_trace h.kahler he u
  simp only [hb,Finset.sum_const_zero] at hr
  linarith

omit [BoundarylessManifold I M] in
theorem MaxLine.turn (h : MaxLine g J u c) {a b : ℝ} (hab : a^2 + b^2 = 1) :
    MaxLine g J (a • u + b • j u) c := by
  have hk := h.kahler.identities x
  have h0 : g.inner x u (j u) = 0 := by
    linarith only [Harnack.kahler_skew h.kahler x u u,g.symm x u (j u)]
  have hg : g.inner x (a • u + b • j u) (a • u + b • j u) = 1 := by
    simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
      h.kahler.orthogonal,g.symm x (j u) u,h0,h.unit]
    linarith only [hab]
  have he (w : TangentSpace I x) : bisec T j (a • u + b • j u) w = bisec T j u w := by
    have hz : T u u w (j w) = 0 := by linarith only [hk.skew u u w (j w)]
    rw [hk.b_add,hk.bisec_smul (paperRm_smul g x),hk.bisec_smul (paperRm_smul g x),
      hk.b_J,map_smul,hk.square,paperRm_smul,hk.smul_second (paperRm_smul g x),hk.neg₂,hz]
    linear_combination (bisec T j u w) * hab
  exact ⟨h.kahler,h.bk,hg,by rw [he,hk.b_symm,he,h.value],h.bound⟩


end AncientKRF.TwoPlanes
end
