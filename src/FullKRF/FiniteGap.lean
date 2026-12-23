import Mathlib.Tactic
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-! # A quantitative displacement gap for a finite isometry group -/
noncomputable section
open Set Function
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Atlas
set_option maxHeartbeats 600000

variable {Γ V : Type*} [Group Γ] [NormedAddCommGroup V]
variable (ρ : Γ →* (V ≃ᵢ V)) {R r : ℝ}

def lower (k : ℕ) : ℝ := (1/2000 : ℝ)^k

theorem lower_pos (k : ℕ) : 0 < lower k := by unfold lower; positivity

theorem lower_le (k : ℕ) : lower k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem lower_lt (k : ℕ) : lower (k+1) < 1 := by
  have h := lower_le k
  unfold lower at *
  rw [pow_succ]
  linarith

/-- The number of steps only depends on the number of displacements.
We permit repetitions and do not need the group law in this step. -/
theorem gap {A : Type*} (d : A → ℝ) (k : ℕ) (hR : 0 < R) (s : Finset A) (hs : s.card ≤ k) :
    ∃ r, lower k * R ≤ r ∧ r ≤ R ∧ ∀ a ∈ s, d a < 800*r → d a < r/2 := by
  classical
  induction k generalizing R s with
  | zero =>
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨R,by simp [lower],le_rfl,by simp [he]⟩
  | succ k ih =>
    by_cases h : ∀ a ∈ s, d a < 800*R → d a < R/2
    · exact ⟨R,mul_le_of_le_one_left hR.le (lower_le _),le_rfl,h⟩
    push Not at h
    obtain ⟨b,hb,_,hbad⟩ := h
    have hc : (s.erase b).card ≤ k := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨r,hl,hu,hr⟩ := ih (R := R/2000) (by positivity) (s.erase b) hc
    refine ⟨r,?_,by linarith,?_⟩
    · unfold lower at *
      rw [pow_succ]
      linarith
    intro a ha hd
    have hn : a ≠ b := by intro he; subst a; linarith
    exact hr a (Finset.mem_erase.mpr ⟨hn,ha⟩) hd

def disp (x : V) (a : Γ) := dist (ρ a x) x

theorem disp_mul (x : V) (a b : Γ) :
    disp ρ x (a*b) ≤ disp ρ x a + disp ρ x b := by
  unfold disp
  rw [map_mul,IsometryEquiv.mul_apply,add_comm]
  exact (dist_triangle _ (ρ a x) _).trans_eq (by rw [(ρ a).dist_eq])

theorem disp_inv (x : V) (a : Γ) : disp ρ x a⁻¹ = disp ρ x a := by
  unfold disp
  rw [← (ρ a).dist_eq (ρ a⁻¹ x) x,← IsometryEquiv.mul_apply,← map_mul,
    mul_inv_cancel,map_one]
  exact dist_comm _ _

def nearby (x : V) (hr : 0 < r) (hg : ∀ a, disp ρ x a < 800*r → disp ρ x a < r/2) :
    Subgroup Γ where
  carrier := {a | disp ρ x a < r/2}
  one_mem' := by
    change disp ρ x 1 < r/2
    rw [disp,map_one]
    change dist x x < r/2
    rw [dist_self]
    positivity
  mul_mem' := by
    intro a b ha hb
    change disp ρ x a < r/2 at ha
    change disp ρ x b < r/2 at hb
    exact hg (a*b) (by linarith [disp_mul ρ x a b])
  inv_mem' := by
    intro a ha
    change disp ρ x a⁻¹ < r/2
    rw [disp_inv]
    exact ha

end Atlas

end Paper
end AncientKRF
end
