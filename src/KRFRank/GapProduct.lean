import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Minimizing the product of the two gap bounds over the two endpoint ranks -/
namespace AncientKRF.Soliton
set_option maxHeartbeats 850000
variable {m u v : ℕ}

def gapProduct (m u v : ℕ) : ℕ := (m+v+1)^u * (m+u+1)^v

theorem gapProduct.symm (m u v : ℕ) : gapProduct m u v = gapProduct m v u :=
  Nat.mul_comm _ _

theorem gapProduct.step (m : ℕ) (hu : u ≤ v) :
    gapProduct m u (v+1) ≤ gapProduct m (u+1) v := by
  let a := m+v+1
  let b := m+u+1
  have hab : b ≤ a := by unfold a b; omega
  have hprod : (a+1)*b ≤ a*(b+1) := by nlinarith only [hab]
  have he : v = u+(v-u) := by omega
  unfold gapProduct
  rw [show m+(v+1)+1 = a+1 by unfold a; omega,
      show m+(u+1)+1 = b+1 by unfold b; omega]
  change (a+1)^u*b^(v+1) ≤ a^(u+1)*(b+1)^v
  calc
    _ = ((a+1)*b)^u * b * b^(v-u) := by
      rw [pow_succ b v,show b^v = b^u*b^(v-u) by rw [← pow_add,← he],mul_pow]
      ring
    _ ≤ (a*(b+1))^u * a * (b+1)^(v-u) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hprod _) hab)
        (Nat.pow_le_pow_left (Nat.le_succ b) _)
    _ = _ := by
      rw [pow_succ a u,show (b+1)^v = (b+1)^u*(b+1)^(v-u) by rw [← pow_add,← he],mul_pow]
      ring

theorem gapProduct.min_ordered (hm : m = u+v) (hu : 2 ≤ u) (hv : u ≤ v) :
    gapProduct m 2 (m-2) ≤ gapProduct m u v := by
  induction u generalizing v with
  | zero => omega
  | succ u ih =>
    rcases eq_or_lt_of_le hu with he|he
    · rw [show u+1 = 2 by omega,show v = m-2 by omega]
    exact (ih (v := v+1) (by omega) (by omega) (by omega)).trans
      (step m (by omega))

theorem gapProduct.lower (hm : m = u+v) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    gapProduct m 2 (m-2) ≤ gapProduct m u v := by
  rcases le_total u v with h|h
  · exact min_ordered hm hu h
  rw [symm m u v]
  exact min_ordered (by omega) hv h

end AncientKRF.Soliton
