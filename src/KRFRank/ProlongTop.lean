import KRFRank.ProlongBracket

/-! # An upper bound on the order forces the top values to annihilate the quadratics -/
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

namespace Prolong
variable (h : Prolong L d P)
include h

omit [FiniteDimensional ℝ V] in
theorem square_eq (he : ∀ u x, commutator P (direction P u) x = 0) (x u : V) :
    df P x (df P x u) = df (df P) x (P x) u := by
  have hh := sub_eq_zero.mp (he u x)
  rw [h.direction_df,h.symm x u] at hh
  exact hh

omit [FiniteDimensional ℝ V] in
theorem self_zero (he : ∀ u x, commutator P (direction P u) x = 0) (x : V) :
    df P x (P x) = 0 := by
  have hh := h.square_eq he x x
  rw [h.euler,map_smul,h.second_euler,add_smul,one_smul] at hh
  exact add_left_cancel (hh.trans (add_zero _).symm)

omit [FiniteDimensional ℝ V] in
theorem square_zero (he : ∀ u x, commutator P (direction P u) x = 0) (x v : V) :
    df P x (df P x v) = 0 := by
  have ha := h.apply_df h x
  rw [show (fun y => df P y (P y)) = fun _ => 0 from funext (h.self_zero he),
    fderiv_const_apply] at ha
  have hb := DFunLike.congr_fun ha.symm v
  rw [add_apply,ContinuousLinearMap.comp_apply,zero_apply,← h.square_eq he] at hb
  rw [← two_smul ℝ] at hb
  exact (smul_eq_zero.mp hb).resolve_left (by norm_num)

omit [FiniteDimensional ℝ V] in
theorem quadratic_zero (he : ∀ u x, commutator P (direction P u) x = 0)
    (k : Prolong L r Q) (hk : ∀ x, commutator P Q x = 0) (x : V) :
    df (df Q) x (P x) (P x) = 0 := by
  have hh := h.commute_identity k hk x (P x)
  rw [← sub_eq_zero.mp (hk x),h.square_zero he,h.self_zero he,map_zero,h.symm x (Q x),
    ← h.square_eq he,h.square_zero he] at hh
  simpa only [sub_zero,zero_add,zero_sub,neg_eq_zero] using hh

end Prolong

def QuadraticTest (L : Submodule ℝ EndV) : Prop :=
  ∀ y : V, y ≠ 0 → ∃ Q, Prolong L 1 Q ∧ ∀ x, df (df Q) x y y ≠ 0

def Active (L : Submodule ℝ EndV) (d : ℕ) : Prop :=
  ∃ P, Prolong L d P ∧ ∃ x, P x ≠ 0

theorem Active.higher (hl : CommutatorClosed L) (ht : QuadraticTest L) (hd : 2 ≤ d)
    (ha : Active L d) : ∃ r > d, Active L r := by
  obtain ⟨P,h,x,hx⟩ := ha
  obtain ⟨Q,k,hk⟩ := ht _ hx
  obtain ⟨i,rfl⟩ : ∃ i, d = i + 1 := ⟨d-1,by omega⟩
  by_contra! hab
  apply hk x
  refine h.quadratic_zero (fun u z => ?_) k (fun z => ?_) x
  · by_contra hn
    exact hab _ (show i+1 < i+1+i by omega) ⟨_,h.bracket (h.lower u) hl,z,hn⟩
  · by_contra hn
    exact hab _ (show i+1 < i+1+1 by omega) ⟨_,h.bracket k hl,z,hn⟩

theorem Active.unbounded (hl : CommutatorClosed L) (ht : QuadraticTest L)
    (ha : Active L 2) (n : ℕ) : ∃ d ≥ n + 2, Active L d := by
  induction n with
  | zero => exact ⟨2,le_rfl,ha⟩
  | succ n ih =>
    obtain ⟨d,hd,hh⟩ := ih
    obtain ⟨r,hr,hr'⟩ := hh.higher hl ht (by omega)
    exact ⟨r,by omega,hr'⟩

end AncientKRF.Holonomy
end
