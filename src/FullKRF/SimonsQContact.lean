import FullKRF.SimonsQCross

/-! # The sharp lower barrier for two Einstein curvature tensors -/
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

theorem lowered (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (hf : ∀ a b, Fixes S (R a b)) (hg : ∀ a b, Fixes S (S a b))
    (he : ric e R = c • (1 : EndV)) (hd : ric e S = c • (1 : EndV)) (a : ℝ) :
    Q e (R - a • S) = Q e R - (2*c*(2*a-a^2)) • S := by
  rw [shift,cross hs hr ht hf he,fixed hs ht hg hd]
  module

/-- At a supporting functional of the lowered tensor, the elliptic
inequality rules out an interior contact parameter. -/
theorem contact (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (hf : ∀ a b, Fixes S (R a b)) (hg : ∀ a b, Fixes S (S a b))
    (he : ric e R = c • (1 : EndV)) (hd : ric e S = c • (1 : EndV)) (hc : 0 < c)
    (p : 𝓡 →ₗ[ℝ] ℝ) (hp : p S = 1) (ha : 0 < p R)
    (hq : 0 ≤ p (Q e (R - p R • S))) (hm : p (Q e R) ≤ 2*c*p R) : 1 ≤ p R := by
  rw [lowered hs hr ht hf hg he hd,map_sub,map_smul,smul_eq_mul,hp,mul_one] at hq
  by_contra! hn
  have hpos : 0 < 2*c*p R*(1-p R) := by
    have := sub_pos.mpr hn
    positivity
  linarith only [hpos,hq,hm]

end Reaction

end AncientKRF.Paper.Simons
end
