import FullKRF.SimonsTurn
import FullKRF.SimonsExtensionCommutes

/-! # A curvature algebra with positive sectional curvature and non-scalar Ricci endomorphism -/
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

variable [FiniteDimensional ℝ V]

/-- A Lie algebra supporting a curvature tensor of positive sectional curvature
is subject to three alternatives. No classification of transitive groups is used. -/
theorem Curvature.ricci_alternative (hr : Curvature H R) (hs : System H)
    (hp : SectionPositive R) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) :
    (∃ r : ℝ, ric e R = r • (1 : EndV)) ∨
    (∀ x y, turn x y ∈ H) ∨
    (∃ J : EndV, (∀ v, J (J v) = -v) ∧ (∀ v w, ⟪J v,w⟫ = -⟪v,J w⟫) ∧
      ∀ A ∈ H, ∀ v, J (A v) = A (J v)) := by
  by_cases he : ∃ r : ℝ, ric e R = r • (1 : EndV)
  · exact Or.inl he
  obtain ⟨P,hP,hn⟩ := hs.proper_projection (hr.jordan hs e) he
  have ht := hr.transitive hs hp
  rcases hP.small_range hn ht hr hp with ⟨x,hx,hx',hl⟩|⟨x,y,hu⟩
  · exact Or.inr (Or.inl (ht.turn_all hP hx hx' hl))
  obtain ⟨J,hJ⟩ := hu.extend ht hP
  exact Or.inr (Or.inr ⟨J,hJ.square,hJ.skew,fun _ ha => hJ.commutes hu ht hP ha⟩)

end AncientKRF.Paper.Simons
end
