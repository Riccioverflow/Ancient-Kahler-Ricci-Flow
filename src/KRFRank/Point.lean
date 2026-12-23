import KRFCover.Descent
import KRFFactor.Flow

/-! # The product with the zero-dimensional complex vector space -/
noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry

namespace AncientKRF.Product
open Whole Descent
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local notation "R" => 𝓘(ℝ,ℝ)
local notation "C" k => 𝓘(ℝ,CSpace k)

def dropPoint (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    (M × CSpace 0) ≃ₘ⟮I.prod (C 0),I⟯ M where
  toFun := Prod.fst
  invFun x := (x,0)
  left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
  right_inv := fun _ => rfl
  contMDiff_toFun := contMDiff_fst
  contMDiff_invFun := contMDiff_id.prodMk contMDiff_const

theorem dropPoint_deriv (x : M × CSpace 0) (v : TangentSpace (I.prod (C 0)) x) :
    mfderiv (I.prod (C 0)) I (dropPoint I M) x v = v.1 := by
  change mfderiv (I.prod (C 0)) I Prod.fst x v = _
  rw [mfderiv_fst]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

theorem dropPoint_iso (g : SmoothRiemannianMetric I M) :
    pullbackMetricCross g (dropPoint I M) = g.prod (euclideanMetric (E := CSpace 0)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  rw [pullbackMetricCross_inner,dropPoint_deriv,dropPoint_deriv,SmoothRiemannianMetric.prod_inner]
  have hz : (u.2 : CSpace 0) = 0 := Subsingleton.elim _ _
  change g.inner x.1 u.1 v.1 = g.inner x.1 u.1 v.1 + ⟪(u.2 : CSpace 0),v.2⟫
  rw [hz,inner_zero_left,add_zero]

end AncientKRF.Product
end
