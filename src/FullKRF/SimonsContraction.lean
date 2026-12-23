import FullKRF.SimonsExpansion

/-! # Bianchi contraction with one skew map takes values in the curvature algebra -/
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

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {P Q : ι → Module.End ℝ V}
    {e : OrthonormalBasis κ ℝ V}

theorem Expansion.contract (he : Expansion H R P Q) (e : OrthonormalBasis κ ℝ V)
    (A : EndV) (x : V) :
    (∑ i, Q i * A * P i) x = ∑ i, R x (e i) (A (e i)) := by
  simp only [he.eq,LinearMap.sum_apply,LinearMap.smul_apply,mul_apply_eq_comp]
  rw [Finset.sum_comm (s := Finset.univ (α := κ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [real_inner_comm _ (P i x),← map_smul,← map_sum,e.sum_repr']

theorem Expansion.ric (he : Expansion H R P Q) (e : OrthonormalBasis κ ℝ V) :
    (∑ i, Q i * P i) = Simons.ric e R := by
  ext x
  simpa [ric_apply] using he.contract e 1 x

theorem Curvature.skew_contraction (h : Curvature H R) (hs : System H) (ha : A ∈ H)
    (e : OrthonormalBasis κ ℝ V) (x : V) :
    (∑ i, R x (e i) (A (e i))) + (∑ i, R x (e i) (A (e i))) =
      -(∑ i, R (e i) (A (e i)) x) := by
  have hh := h.cross_sum hs ha e x
  have hc : ∑ i, (R x (e i) (A (e i)) + R (e i) (A (e i)) x - R x (A (e i)) (e i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hz := h.cyclic x (e i) (A (e i))
    rwa [h.alt (A (e i)) x,LinearMap.neg_apply,← sub_eq_add_neg] at hz
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hc
  linear_combination (norm := abel) hc + hh

theorem Expansion.triple (he : Expansion H R P Q) (h : Curvature H R)
    (hs : System H) (ha : A ∈ H) (e : OrthonormalBasis κ ℝ V) :
    (∑ i, Q i * A * P i) ∈ H := by
  have hh : (2:ℝ) • (∑ i, Q i * A * P i) = -(∑ i, R (e i) (A (e i))) := by
    apply LinearMap.ext
    intro x
    rw [two_smul,LinearMap.add_apply,he.contract e,LinearMap.neg_apply,LinearMap.sum_apply]
    exact h.skew_contraction hs ha e x
  exact (Submodule.smul_mem_iff H (by norm_num : (2:ℝ) ≠ 0)).mp
    (hh.symm ▸ H.neg_mem (H.sum_mem fun _ _ => h.mem _ _))

end AncientKRF.Paper.Simons
end
