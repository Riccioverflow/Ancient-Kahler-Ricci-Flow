import FullKRF.SimonsPair

/-! # The action of a skew endomorphism has kernel equal to the kernel of its square -/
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


variable {ι : Type*} [Fintype ι]
theorem skew_pair (h : System H) (ha : A ∈ H) (e : OrthonormalBasis ι ℝ V) (R T : 𝓡) :
    pair e (act A R) T + pair e R (act A T) = 0 := by
  have h₁ : (∑ i, ∑ j, ∑ k, ⟪R (A (e i)) (e j) (e k),T (e i) (e j) (e k)⟫) +
      (∑ i, ∑ j, ∑ k, ⟪R (e i) (e j) (e k),T (A (e i)) (e j) (e k)⟫) = 0 := by
    conv_lhs => lhs; rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    conv_lhs => lhs; rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ =>
      skew_sum h ha e ((R.flip (e j)).flip (e k)) ((T.flip (e j)).flip (e k))
  have h₂ : (∑ i, ∑ j, ∑ k, ⟪R (e i) (A (e j)) (e k),T (e i) (e j) (e k)⟫) +
      (∑ i, ∑ j, ∑ k, ⟪R (e i) (e j) (e k),T (e i) (A (e j)) (e k)⟫) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    conv_lhs => lhs; rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ =>
      skew_sum h ha e ((R (e i)).flip (e k)) ((T (e i)).flip (e k))
  have h₃ : (∑ i, ∑ j, ∑ k, ⟪R (e i) (e j) (A (e k)),T (e i) (e j) (e k)⟫) +
      (∑ i, ∑ j, ∑ k, ⟪R (e i) (e j) (e k),T (e i) (e j) (A (e k))⟫) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => skew_sum h ha e (R (e i) (e j)) (T (e i) (e j))
  simp only [pair,act_eval,inner_sub_left,inner_sub_right,h.skew ha,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  linarith only [h₁,h₂,h₃]

theorem act_twice [FiniteDimensional ℝ V] (h : System H) (ha : A ∈ H)
    (he : act A (act A R) = 0) : act A R = 0 := by
  let e := stdOrthonormalBasis ℝ V
  have hh := skew_pair h ha e R (act A R)
  rw [he,pair_zero,add_zero] at hh
  exact pair_pos e hh


end AncientKRF.Paper.Simons
end
