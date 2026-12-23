import FullKRF.DualSupport
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Positivity

/-! # A bound at a perturbed contact with a dual support -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

def Inward (L : Set D) (S : X) (F : X → X) : Prop :=
  ∀ T, cone L T → ∀ p ∈ base L S, p T = 0 → 0 ≤ p (F T)

theorem lower_distance {B M r : ℝ} {U : X}
    (hp : ‖p‖ ≤ B) (ht : 0 ≤ p T) (ht' : p T ≤ r)
    (hu : ‖U‖ ≤ M) :
    ‖T - (T - r • U - p (T - r • U) • S)‖ ≤ (M + (1+B*M)*‖S‖) * r := by
  have hr := ht.trans ht'
  have h₁ : ‖r • U‖ ≤ M*r := by
    rw [norm_smul,Real.norm_of_nonneg hr,mul_comm]
    exact mul_le_mul_of_nonneg_right hu hr
  have h₂ : ‖p (T - r • U)‖ ≤ (1+B*M)*r := by
    rw [map_sub]
    apply (norm_sub_le _ _).trans
    rw [Real.norm_of_nonneg ht,add_mul,one_mul,mul_assoc]
    exact add_le_add ht' ((p.le_opNorm _).trans (mul_le_mul hp h₁
      (norm_nonneg _) ((norm_nonneg _).trans hp)))
  rw [show T - (T - r • U - p (T - r • U) • S) =
    r • U + p (T - r • U) • S by abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul (p (T - r • U)) S,add_mul,mul_right_comm (1+B*M)]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

theorem inward_at_nearby {B C r : ℝ} {F : X → X} {Y : X} {K : NNReal} {W : Set X}
    (hf : LipschitzOnWith K F W) (ht : T ∈ W) (hy : Y ∈ W) (hp : ‖p‖ ≤ B)
    (hd : ‖T - Y‖ ≤ C*r) (hi : 0 ≤ p (F Y)) :
    -p (F T) ≤ B * (K : ℝ) * C * r := by
  have hh : ‖F Y - F T‖ ≤ (K : ℝ) * ‖T - Y‖ := by
    rw [norm_sub_rev T Y,← dist_eq_norm,← dist_eq_norm]
    exact hf.dist_le_mul _ hy _ ht
  calc
    _ ≤ p (F Y) - p (F T) := by linarith only [hi]
    _ ≤ ‖p (F Y - F T)‖ := by rw [map_sub,Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ B * ((K : ℝ) * (C*r)) := (p.le_opNorm _).trans
      (mul_le_mul hp (hh.trans (mul_le_mul_of_nonneg_left hd K.coe_nonneg))
        (norm_nonneg _) ((norm_nonneg _).trans hp))
    _ = _ := by ring

end DualSlice

end Paper
end AncientKRF
end
