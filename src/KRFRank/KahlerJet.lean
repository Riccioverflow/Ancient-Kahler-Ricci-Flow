import KRFRank.KahlerAction

/-! # The second Bianchi identity symmetrizes the holomorphic derivative -/
noncomputable section
open scoped ContDiff Topology
open Set Filter
namespace AncientKRF.Holonomy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false

local notation "EndV" => V →L[ℝ] V
local notation "df" => fderiv ℝ
variable {L : Submodule ℝ (V →L[ℝ] V)} {d r : ℕ} {P Q : V → V}

local notation "Form" => V →L[ℝ] V →L[ℝ] ℝ
variable {G : V →L[ℝ] V →L[ℝ] ℝ} {J : V →L[ℝ] V} {x u y : V}

local notation "ActionV" => V → V → V →L[ℝ] V
variable {R : V → V → V →L[ℝ] V} {D : V → V → V → V →L[ℝ] V}

structure KahlerJet (J : EndV) (D : V → ActionV) : Prop where
  action : ∀ p, KahlerAction J (D p)
  bianchi : ∀ p a b, D p a b + D a b p + D b p a = 0

def derivativeAction (J : EndV) (D : V → ActionV) (p a b : V) : EndV :=
  complexAction J (D p) a b - J * complexAction J (D (J p)) a b

private theorem balance {F : Type*} [AddCommGroup F] {a b c d : F}
    (h : a - c = b - d) : a - b = c - d := by
  rw [show a = b - d + c from (sub_eq_iff_eq_add.mp h)]
  abel

namespace KahlerJet
variable (h : KahlerJet J D)
include h

omit [FiniteDimensional ℝ V] in
theorem difference (p a b : V) : D p a b - D a p b = -D b p a := by
  have he := h.bianchi p a b
  rw [(h.action a).skew b p,← sub_eq_add_neg] at he
  exact eq_neg_iff_add_eq_zero.mpr he

omit [FiniteDimensional ℝ V] in
theorem rotated (p a b : V) : D (J p) a b - D (J a) p b = D a (J p) b - D p (J a) b := by
  have he : D (J p) a b - D a (J p) b = D (J a) p b - D p (J a) b := by
    rw [h.difference,h.difference,(h.action b).skew (J p),(h.action b).skew (J a),
      (h.action b).exchange a p]
  exact balance he

omit [FiniteDimensional ℝ V] in
theorem complex_rotated (p a b : V) :
    complexAction J (D (J p)) a b - complexAction J (D (J a)) p b =
      J * (complexAction J (D a) p b - complexAction J (D p) a b) := by
  rw [mul_sub,← (h.action a).turn,← (h.action p).turn]
  simp only [complexAction]
  rw [add_sub_add_comm,← mul_sub,h.rotated,h.rotated,mul_sub]
  abel

omit [FiniteDimensional ℝ V] in
theorem first (b p a : V) : derivativeAction J D p a b = derivativeAction J D a p b := by
  unfold derivativeAction
  apply balance
  rw [← mul_sub,h.complex_rotated]
  ext z
  change _ = J (J _)
  rw [(h.action p).square]
  exact DFunLike.congr_fun (neg_sub (complexAction J (D a) p b)
    (complexAction J (D p) a b)).symm z

omit [FiniteDimensional ℝ V] in
theorem last (b p a z : V) : derivativeAction J D p a b z = derivativeAction J D p z b a := by
  change complexAction J (D p) a b z - J (complexAction J (D (J p)) a b z) =
    complexAction J (D p) z b a - J (complexAction J (D (J p)) z b a)
  rw [(h.action p).symmetric b a z,(h.action (J p)).symmetric b a z]

def tensor (b : V) : V →L[ℝ] V →L[ℝ] EndV :=
  LinearMap.toContinuousLinearMap (show V →ₗ[ℝ] V →L[ℝ] EndV from
    { toFun := fun p => symmetricForm (fun a => derivativeAction J D p a b) (h.last b p)
      map_add' := by
        intro p q
        ext a z
        change derivativeAction J D (p+q) a b z =
          derivativeAction J D p a b z + derivativeAction J D q a b z
        rw [h.first b (p+q),h.first b p,h.first b q,h.last b a (p+q),map_add,h.last b a z p,
          h.last b a z q]
      map_smul' := by
        intro t p
        ext a z
        change derivativeAction J D (t • p) a b z = t • derivativeAction J D p a b z
        rw [h.first b (t • p),h.first b p,h.last b a (t • p),map_smul,h.last b a z p] })

theorem symmetric (b : V) : SymmetricThree (h.tensor b) :=
  ⟨h.first b,h.last b⟩

end KahlerJet

end AncientKRF.Holonomy
end
