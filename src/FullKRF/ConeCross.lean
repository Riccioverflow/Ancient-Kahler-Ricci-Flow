import FullKRF.ConeParts

/-! # Cancellation of the Bianchi terms in the mixed reaction -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

namespace Pinching

def Bianchi (R : Form ι) := ∀ a b c d, R.eval a b c d - R.eval a d c b + R.eval a c d b = 0

omit [Fintype ι] in
theorem exchange (R : Form ι) (a b c d : Vec ι) :
    R.eval a b c d = R.eval d c b a := by
  rw [R.swap,R.skew c,R.skew' d c,neg_neg]

theorem product_bianchi (h : ι → ℝ) : Bianchi (product h) := by
  intro a b c d
  simp only [product,kn]
  rw [diag_comm h d b,diag_comm h c b,diag_comm h d c,
    dotProduct_comm d b,dotProduct_comm c b,dotProduct_comm d c]
  ring

variable [DecidableEq ι] {R : Form ι} (h : ι → ℝ)

theorem cross_product (hb : Bianchi R) (a b c d : Vec ι) :
    cross R (product h) a b c d =
      2 * (kn (ric R) (diag h) a b c d + kn (weighted R h) dotProduct a b c d) := by
  simp only [cross,sq_product,mix_product,kn]
  rw [R.swap c d (act h a) b,R.swap c d a (act h b),
    exchange R b c d (act h a),exchange R b d c (act h a),
    exchange R b (act h c) d a,exchange R b (act h d) c a]
  linear_combination 2 * hb (act h a) b c d + 2 * hb a (act h b) c d +
    2 * hb a b (act h c) d + 2 * hb a b c (act h d)

theorem q_product (a b c d : Vec ι) :
    q (product h) a b c d =
      kn (ric (product h)) (diag h) a b c d +
      kn (weighted (product h) h) dotProduct a b c d := by
  have hh := cross_product h (product_bianchi h) a b c d
  rw [self_cross] at hh
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hh

end Pinching

end AncientKRF.Paper.Isotropic
end
