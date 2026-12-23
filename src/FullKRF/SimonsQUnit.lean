import FullKRF.SimonsQAlgebra

/-! # Order unit supplied by a positive invariant Einstein tensor -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

namespace Reaction
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {S : Rigidity.Operator V} {c : ℝ}
open DifferentialGeometry.Geometry.Curvature Isotropic Isotropic.Pinching
local notation "Pairs" => Vec ι × Vec ι

open Matrix Set Filter Topology TensorNorm
variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
def ricMap (e : OrthonormalBasis ι ℝ V) : 𝓡 →ₗ[ℝ] EndV where
  toFun := ric e
  map_add' R T := by
    ext x
    simp only [LinearMap.add_apply,ric_apply,Finset.sum_add_distrib]
  map_smul' r R := by
    ext x
    simp only [LinearMap.smul_apply,ric_apply,Finset.smul_sum,RingHom.id_apply]

theorem symmetric_weak (hs : System H) (hr : Curvature H S)
    (hi : Invariant S) (he : ric e S = c • (1 : EndV)) (hc : 0 < c) :
    weak e S := by
  have h := span_system hs hr hi
  have hw (x y z w) : 0 ≤ twoWeight S x y z w := by
    have h₁ := h.metric_nonneg (raise S x y + raise S z w)
    rw [metric_self h (span_curvature hr) hi he] at h₁
    exact nonneg_of_mul_nonneg_right h₁ (by positivity)
  intro p _
  rw [twoWeight_score]
  exact add_nonneg (hw _ _ _ _) (hw _ _ _ _)

theorem symmetric_unit (hs : System H) (hr : Curvature H S)
    (hi : Invariant S) (he : ric e S = c • (1 : EndV)) (hc : 0 < c) :
    DualSlice.UnitPoint (tests (CurvatureTrace.span S) e) S :=
  unitPoint (span_system hs hr hi) (span_curvature hr) hi he hc
    (symmetric_weak hs hr hi he hc)

end Reaction

end AncientKRF.Paper.Simons
end
