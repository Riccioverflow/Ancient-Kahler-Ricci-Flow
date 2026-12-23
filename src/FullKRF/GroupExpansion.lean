import FullKRF.FiniteMean

/-! # First-order displacement coordinates on a compact group -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- Left and right multiplication act by affine isometries in a normed space.
The last estimate bounds the error in replacing a small product by a sum. -/
structure Expansion (G V : Type*) [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] where
  D : G → V
  one : D 1 = 0
  faithful : Function.Injective D
  compact : IsCompact (range D)
  left : ∀ a : G, ∃ L : V →ₗᵢ[ℝ] V, ∀ x, D (a*x) = D a + L (D x)
  right : ∀ b : G, ∃ R : V →ₗᵢ[ℝ] V, ∀ x, D (x*b) = D b + R (D x)
  error : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ x y, ‖D y‖ ≤ r →
    ‖D (x*y) - (D x + D y)‖ ≤ ε * ‖D x‖

namespace Expansion
variable (p : Expansion G V)

theorem triangle (a b : G) : ‖p.D (a*b)‖ ≤ ‖p.D a‖ + ‖p.D b‖ := by
  obtain ⟨L,hL⟩ := p.left a
  rw [hL]
  exact (norm_add_le _ _).trans_eq (by rw [L.norm_map])

theorem norm_pow (a : G) (n : ℕ) : ‖p.D (a^n)‖ ≤ (n:ℝ) * ‖p.D a‖ := by
  induction n with
  | zero => simp [p.one]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (p.triangle _ _).trans (add_le_add_left ih _)

theorem translate (a b : G) :
    ∃ T : V →ₗᵢ[ℝ] V, ∀ x, p.D (a*x*b) = p.D (a*b) + T (p.D x) := by
  obtain ⟨L,hL⟩ := p.left a
  obtain ⟨R,hR⟩ := p.right b
  refine ⟨R.comp L,fun x => ?_⟩
  rw [hR,hL,hR,map_add]
  exact (add_assoc _ _ _).symm

theorem pow_error {r ε : ℝ} (h : ∀ x y, ‖p.D y‖ ≤ r →
    ‖p.D (x*y) - (p.D x + p.D y)‖ ≤ ε * ‖p.D x‖)
    (a : G) (n : ℕ) (hn : (n:ℝ) * ‖p.D a‖ ≤ r) :
    ‖p.D (a^n) - (n:ℝ) • p.D a‖ ≤ ε * ((n:ℝ) * ‖p.D a‖) := by
  induction n with
  | zero => simp [p.one]
  | succ n ih =>
    have hn' : (n:ℝ) * ‖p.D a‖ ≤ r :=
      (mul_le_mul_of_nonneg_right (by simp) (norm_nonneg _)).trans hn
    have he := h a (a^n) ((p.norm_pow a n).trans hn')
    rw [pow_succ',Nat.cast_succ,add_smul,one_smul]
    calc
      _ = ‖(p.D (a*a^n) - (p.D a + p.D (a^n))) +
          (p.D (a^n) - (n:ℝ) • p.D a)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add he (ih hn')).trans_eq (by ring))

end Expansion

end Conjugacy

end Paper
end AncientKRF
end
