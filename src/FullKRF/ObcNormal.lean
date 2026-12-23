import FullKRF.ObcMatrix

/-! # Cancelling the two real normal terms in the complex inner product -/
noncomputable section
namespace AncientKRF.Paper.Orthogonal
open Matrix
set_option maxHeartbeats 1300000
variable {ι : Type*} [Fintype ι]

namespace Blocks

def dot (x y : ι → ℝ) := ∑ i, x i * y i

variable (P : Blocks ι) (c : ℝ) (u v : ι → ℝ)

/-- Add the square of a real linear functional on the two factors. -/
def update : Blocks ι where
  A i j := P.A i j + c * u i * u j
  B i j := P.B i j + c * v i * v j
  C i j := P.C i j + c * u i * v j

omit [Fintype ι] in
theorem update_symmetric (hs : P.symmetric) : (P.update c u v).symmetric := by
  constructor
  · intro i j
    dsimp only [update]
    rw [hs.1 i j]
    ring
  · intro i j
    dsimp only [update]
    rw [hs.2 i j]
    ring

theorem update_eval (x y : ι → ℝ) :
    (P.update c u v).eval x y = P.eval x y + c * (dot u x + dot v y)^2 := by
  simp only [eval,update,dot,← Finset.sum_add_distrib,sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem update_pairing :
    (P.update c u v).pairing = P.pairing + c * P.eval v (-u) := by
  simp only [pairing,eval,update,Pi.neg_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The trace is unchanged if both symplectic rotations of the added
squares are null and their mutual symplectic pairing vanishes. -/
theorem two_squares (w z : ι → ℝ) (hs : P.symmetric)
    (hn : P.eval v (-u) = 0) (hn' : P.eval z (-w) = 0)
    (hz : dot u z + dot v (-w) = 0)
    (hp : ∀ x y, 0 ≤ P.eval x y + c * ((dot u x + dot v y)^2 + (dot w x + dot z y)^2)) :
    0 ≤ P.pairing := by
  have he : 0 ≤ ((P.update c u v).update c w z).pairing := by
    apply positive _ ((P.update c u v).update_symmetric c w z (P.update_symmetric c u v hs))
    intro x y
    rw [update_eval,update_eval,add_assoc,← mul_add]
    exact hp x y
  simpa only [update_pairing,update_eval,hn,hn',hz,zero_pow (by decide : 2 ≠ 0),mul_zero,
    add_zero] using he

end Blocks
end AncientKRF.Paper.Orthogonal
end
