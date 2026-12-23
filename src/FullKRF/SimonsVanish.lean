import FullKRF.SimonsInvariance
import FullKRF.SimonsJet
import FullKRF.SimonsZeroRicci
import FullKRF.SimonsSpans

/-! # A curvature derivative in an irreducible nontransitive curvature system vanishes -/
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


variable [FiniteDimensional ℝ V] {D : V → Rigidity.Operator V}

theorem Curvature.scalar_ric (h : Curvature H T) (hs : System H) (hr : Curvature H R)
    (hi : Spans R) (hn : Nontransitive H)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) :
    ∃ c : ℝ, ∀ y, ric e T y = c • y :=
  hi.scalar (h.ric_symm hs e) fun a b => h.ric_comm hs (hr.mem a b)
    (invariance hs (hi.irreducible hr) hn hr h a b) e

theorem Jet.vanish (h : Jet H D) (hs : System H) (hr : Curvature H R)
    (hi : Spans R) (hn : Nontransitive H) (hd : Module.finrank ℝ V ≠ 2) (x : V) :
    D x = 0 := by
  let e := stdOrthonormalBasis ℝ V
  have he (i) : D (e i) = 0 :=
    (h.good _).zero_of_ric hs (symmetric hs (hi.irreducible hr) hn (h.good _))
      (h.ric_vanish hs e (by simpa using hd)
        (fun x => (h.good x).scalar_ric hs hr hi hn e) i)
  apply e.toBasis.ext
  intro i
  apply e.toBasis.ext
  intro j
  have hh := h.cyclic x (e i) (e j)
  rw [he,he] at hh
  simpa using hh

end AncientKRF.Paper.Simons
end
