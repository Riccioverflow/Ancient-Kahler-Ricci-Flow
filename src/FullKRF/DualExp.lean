import FullKRF.DualNearby
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-! # Exponential tests on a compact dual base -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

def speed (k H z : ℝ) := Real.exp (k*(z-H))
def bump (k H z : ℝ) := speed k H z / k

variable {k H a b : ℝ}

theorem speed_pos (k H a : ℝ) : 0 < speed k H a := Real.exp_pos _

theorem speed_le (hk : 0 ≤ k) (ha : a ≤ H) : speed k H a ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr ha))

theorem bump_le (hk : 1 ≤ k) (H a : ℝ) : bump k H a ≤ speed k H a :=
  div_le_self (speed_pos _ _ _).le hk

theorem bump_mono (hk : 0 < k) (h : bump k H a ≤ bump k H b) : a ≤ b := by
  unfold bump speed at h
  rwa [div_le_div_iff_of_pos_right hk,Real.exp_le_exp,mul_le_mul_iff_right₀ hk,
    sub_le_sub_iff_right] at h

theorem bump_rate {f : ℝ → ℝ} {t d : ℝ}
    (hk : 0 < k) (H : ℝ) (hd : HasDerivAt f d t) :
    HasDerivAt (fun u => bump k H (f u)) (speed k H (f t) * d) t := by
  have h := (((hd.sub_const H).const_mul k).exp).div_const k
  rw [show Real.exp (k*(f t-H)) * (k*d) / k = speed k H (f t)*d by
    unfold speed
    field_simp] at h
  exact h

def Variation (L : Set D) (S : X) (f : D → ℝ) (U : D → X) : Prop :=
  ∀ p ∈ base L S, ∀ q ∈ base L S, HasDerivAt
    (fun t : ℝ => f ((1-t) • p + t • q)) (q (U p) - p (U p)) 0

theorem Variation.contact {f : D → ℝ} {U : D → X} (hd : Variation L S f U)
    (hp : p ∈ base L S) (hk : 0 < k)
    (hm : ∀ q ∈ base L S, p T - bump k H (a + f p) ≤ q T - bump k H (a + f q)) :
    let r := speed k H (a + f p)
    ∀ q ∈ base L S, p (T - r • U p) ≤ q (T - r • U p) := by
  apply supporting_of_touch (φ := fun q => bump k H (a + f q)) hp _
    (eventually_mem_nhdsWithin.mono hm)
  intro q hq
  have h := bump_rate hk H ((hd p hp q hq).const_add a)
  simp only [sub_zero,one_smul,zero_smul,add_zero,mul_sub] at h
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact h

end DualSlice

end Paper
end AncientKRF
end
