import KRFRank.WeightProjection
import KRFRank.PrimitiveIdentity

/-! # A scalar upper support for the product of the two Hessian eigenvalues -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {σ : ℝ}

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.MetricTrace

theorem product_smooth (g : SmoothRiemannianMetric I₄ M) :
    ContMDiff I₄ 𝓘(ℝ,ℝ) ∞ (hessianProduct g) := by
  have hr := metricScalar_smooth g
  have h := normSq0S_smooth g (metricRicci g)
  exact (contMDiff_const.sub ((contMDiff_const (c := (2:ℝ))).mul hr)).add
    ((hr.pow 2).sub ((contMDiff_const (c := (2:ℝ))).mul h))

theorem product_support (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hb : BKAt g J p) {w : TangentSpace I₄ p} (hw : g.inner p w w = 1) :
    hessianProduct g p ≤ 4 * (2 - metricScalarAt g p) * hessFun g f p w w := by
  obtain ⟨e,a,b,h⟩ := weight_frame hk hb finrank_euclideanSpace_fin
  have ht : ∑ i, (e.repr w i)^2 = 1 := by
    have hh : g.inner p w w = ∑ i, (e.repr w i)^2 := by
      conv_lhs => arg 1; rw [← e.sum_repr w]
      simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,h.coord,sq]
    exact hh.symm.trans hw
  have he := h.hess_sum hs 1 w
  rw [signed_hess,one_mul] at he
  simp only [one_mul] at he
  rw [hessianProduct_eq h,h.trace,he,Finset.mul_sum]
  conv_lhs => rw [← mul_one (8*a*b),← ht,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold rate
  split
  · nlinarith only [sq_nonneg (a*e.repr w i)]
  nlinarith only [sq_nonneg (b*e.repr w i)]

end AncientKRF.Soliton
end
