import FullKRF.SimonsQScore

/-! # Quantitative inward pointing at a negative minimum over complex two-planes -/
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
open DifferentialGeometry.Geometry.Curvature Isotropic Isotropic.Pinching
local notation "Pairs" => Vec ι × Vec ι

variable [DecidableEq ι]

theorem negative_estimate {D : Form ι} {L δ : ℝ} {z w : Vec ι}
    (hd : D.Bound L) (hp : Ortho z w) (he : D.sec z w = -δ)
    (hm : ∀ a b, Ortho a b → D.sec z w ≤ D.sec a b) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    4*(Fintype.card ι : ℝ)^2 * (4*L+4) * D.sec z w ≤ D.reaction z w := by
  have hh (a b : Vec ι) (h : Ortho a b) : (D.shift δ).sec a b = D.sec a b + δ := by
    rw [Form.shift_sec,← space_sec,h.space,mul_one]
  have hl : (D.shift δ).PositiveCone := by
    apply of_ortho
    intro a b hab
    rw [hh a b hab]
    linarith only [hm a b hab,he]
  have hz : (D.shift δ).sec z w = 0 := by rw [hh z w hp,he,neg_add_cancel]
  have hc := (D.shift δ).sharp_of_mixed z w
    (fun a b _ _ _ => Form.mixed_at_zero hl hz a b)
  have ha := Form.sharp_error hd hp.first hp.second hδ hδ'
  have hs : 0 ≤ D.square z w := by unfold Form.square; positivity
  rw [he,Form.reaction]
  linarith only [hs,hc,ha]

theorem inward {L : ℝ} (hs : System H) (hr : Curvature H R)
    (e : OrthonormalBasis ι ℝ V) (hd : (frame e _ (alg hs hr)).Bound L)
    {p : Pairs} (hp : Ortho p.1 p.2) (hn : score e p R < 0)
    (hb : -1 ≤ score e p R) (hm : ∀ a b, Ortho a b → score e p R ≤ score e (a,b) R) :
    4*(Fintype.card ι : ℝ)^2 * (4*L+4) * score e p R ≤ score e p (Q e R) := by
  rcases p with ⟨z,w⟩
  simp only [score_Q hs hr,score_sec hs hr] at hn hb hm ⊢
  exact negative_estimate hd hp (neg_neg _).symm hm (neg_nonneg.mpr hn.le) (neg_le.mp hb)

end Reaction

end AncientKRF.Paper.Simons
end
