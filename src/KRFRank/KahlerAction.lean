import KRFRank.CubicOperator

/-! # The complex linear part of a Kähler curvature action yields a symmetric bilinear map -/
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

structure KahlerAction (J : EndV) (R : ActionV) : Prop where
  square : ∀ a, J (J a) = -a
  skew : ∀ a b, R a b = -R b a
  exchange : ∀ a b, R a (J b) = R b (J a)
  invariant : ∀ a b, R (J a) (J b) = R a b
  commute : ∀ a b c, R a b (J c) = J (R a b c)
  cyclic : ∀ a b c, R a b c + R b c a + R c a b = 0

def complexAction (J : EndV) (R : ActionV) (a b : V) : EndV :=
  R a b + J * (R a (J b))

def symmetricForm (T : V → EndV) (ht : ∀ a b, T a b = T b a) :
    V →L[ℝ] EndV :=
  LinearMap.toContinuousLinearMap (show V →ₗ[ℝ] EndV from
    { toFun := T
      map_add' := by
        intro a b
        ext c
        rw [ht,map_add,ht c a,ht c b]
        rfl
      map_smul' := by
        intro t a
        ext c
        rw [ht,map_smul,ht c a]
        rfl })

namespace KahlerAction
variable (h : KahlerAction J R)
include h

omit [FiniteDimensional ℝ V] in
theorem turn (a b : V) : complexAction J R (J a) b = J * complexAction J R a b := by
  rw [complexAction,complexAction,h.invariant,h.skew (J a) b,h.exchange b a]
  ext c
  change -R a (J b) c + J (R a b c) = J (R a b c + J (R a (J b) c))
  rw [map_add,h.square,add_comm]

omit [FiniteDimensional ℝ V] in
theorem difference (a b c : V) : R a b c - R c b a = R a c b := by
  have hh := h.cyclic a b c
  rw [h.skew b c,h.skew c a,neg_apply,neg_apply,← sub_eq_add_neg,← sub_eq_add_neg] at hh
  exact sub_eq_zero.mp hh

omit [FiniteDimensional ℝ V] in
theorem symmetric (b a c : V) : complexAction J R a b c = complexAction J R c b a := by
  change R a b c + J (R a (J b) c) = R c b a + J (R c (J b) a)
  rw [← sub_eq_zero,add_sub_add_comm,← map_sub,h.difference,h.difference,h.commute,h.square,
    add_neg_cancel]

theorem test (hl : ∀ A ∈ L, J * A ∈ L) (hr : ∀ a b, R a b ∈ L)
    (hp : ∀ y, y ≠ 0 → R y (J y) y ≠ 0) : QuadraticTest L := by
  apply quadratic_test
  intro y hy
  refine ⟨symmetricForm (fun a => complexAction J R a y) (h.symmetric y),h.symmetric y,
    fun a => L.add_mem (hr a y) (hl _ (hr a (J y))),?_⟩
  have hz : R y y = 0 := by
    have hh := h.skew y y
    have he : (2:ℝ) • R y y = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hh
    exact (smul_eq_zero.mp he).resolve_left (by norm_num)
  change R y y y + J (R y (J y) y) ≠ 0
  rw [hz,zero_apply,zero_add]
  intro h₀
  have hh := h.square (R y (J y) y)
  rw [h₀,map_zero,eq_comm,neg_eq_zero] at hh
  exact hp y hy hh

end KahlerAction

end AncientKRF.Holonomy
end
