import FullKRF.SimonsRicJordan
import FullKRF.SimonsNormalizer

/-! # Symmetric operators preserving the skew algebra by anticommutators -/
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

/-- A symmetric endomorphism preserving the Lie algebra by anticommutators
and commuting with its skew centralizer. -/
structure Jordan (H : Submodule ℝ EndV) (A : EndV) : Prop where
  symm : A.IsSymmetric
  anti : ∀ ⦃X⦄, X ∈ H → A * X + X * A ∈ H
  central : ∀ Z : EndV, Skew (innerₗ V) Z → (∀ X ∈ H, X * Z = Z * X) → A * Z = Z * A

theorem Curvature.jordan (h : Curvature H R) (hs : System H)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ V) : Jordan H (ric e R) :=
  ⟨h.ric_symm hs e,fun _ => h.ric_anti hs e,fun _ _ => h.ric_central e⟩

namespace Jordan

theorem one (H : Submodule ℝ EndV) : Jordan H 1 := by
  refine ⟨fun _ _ => rfl,fun X hx => ?_,fun Z _ _ => by rw [one_mul,mul_one]⟩
  rw [one_mul,mul_one]
  exact H.add_mem hx hx

theorem add (ha : Jordan H A) (hb : Jordan H B) : Jordan H (A + B) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,
      ha.symm,hb.symm]
  · intro X hx
    convert H.add_mem (ha.anti hx) (hb.anti hx) using 1
    noncomm_ring
  intro Z hz hc
  rw [add_mul,mul_add,ha.central Z hz hc,hb.central Z hz hc]

theorem smul (ha : Jordan H A) (r : ℝ) : Jordan H (r • A) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [LinearMap.smul_apply,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,
      ha.symm]
  · intro X hx
    rw [smul_mul_assoc,mul_smul_comm,← smul_add]
    exact H.smul_mem r (ha.anti hx)
  intro Z hz hc
  rw [smul_mul_assoc,mul_smul_comm,ha.central Z hz hc]

theorem sub (ha : Jordan H A) (hb : Jordan H B) : Jordan H (A - B) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using ha.add (hb.smul (-1))

theorem act (ha : Jordan H A) (hs : System H) (hb : B ∈ H) :
    Jordan H (A * B - B * A) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,inner_sub_left,inner_sub_right,
      ha.symm (B x) y,hs.skew hb (A x) y,hs.skew hb x (A y),ha.symm x (B y)]
    ring
  · intro X hx
    have h := H.sub_mem (ha.anti (hs.closed hb hx)) (hs.closed hb (ha.anti hx))
    convert h using 1
    noncomm_ring
  intro Z hz hc
  rw [sub_mul,mul_sub,mul_assoc,mul_assoc,hc B hb,ha.central Z hz hc,
    ← mul_assoc,← mul_assoc,ha.central Z hz hc,hc B hb,mul_assoc,mul_assoc]

end Jordan

end AncientKRF.Paper.Simons
end
