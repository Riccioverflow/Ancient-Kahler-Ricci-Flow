import KRFRank.QuadraticOperator

/-! # The cubic of a symmetric trilinear operator recovers the entire operator -/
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

open NormedSpace
variable {A B : V →L[ℝ] V}

def cubic (T : V →L[ℝ] V →L[ℝ] EndV) (x : V) := T x x x

variable {T : V →L[ℝ] V →L[ℝ] V →L[ℝ] V}

structure SymmetricThree (T : V →L[ℝ] V →L[ℝ] EndV) : Prop where
  first : ∀ a b, T a b = T b a
  last : ∀ a b c, T a b c = T a c b

namespace SymmetricThree

omit [FiniteDimensional ℝ V] in
theorem cubic_df (h : SymmetricThree T) (x : V) :
    df (cubic T) x = (3:ℝ) • T x x := by
  change df (fun x => T x (id x) (id x)) x = _
  have hi := hasFDerivAt_id (𝕜 := ℝ) x
  rw [((T.hasFDerivAt.clm_apply hi).clm_apply hi).fderiv]
  ext y
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply,id,smul_apply,h.first y x,h.last x y x]
  module

omit [FiniteDimensional ℝ V] in
theorem prolong (h : SymmetricThree T) (hm : ∀ a b, T a b ∈ L) :
    Prolong L 2 (cubic T) where
  smooth := ((T.contDiff.clm_apply contDiff_id).clm_apply contDiff_id)
  mem x := by rw [h.cubic_df]; exact L.smul_mem _ (hm _ _)
  euler x := by
    rw [h.cubic_df,smul_apply,show ((2:ℕ):ℝ)+1 = 3 by norm_num]
    rfl

omit [FiniteDimensional ℝ V] in
theorem polarize (h : SymmetricThree T) (he : ∀ z, cubic T z = 0) (a b : V) : T a b = 0 := by
  have hh (x : V) : T x x = 0 := by
    have hd := h.cubic_df x
    rw [show cubic T = fun _ => 0 from funext he,fderiv_const_apply] at hd
    exact (smul_eq_zero.mp hd.symm).resolve_left (by norm_num)
  have hk := hh (a+b)
  simp only [map_add,add_apply,hh,h.first b a,zero_add,add_zero] at hk
  rw [← two_smul ℝ] at hk
  exact (smul_eq_zero.mp hk).resolve_left (by norm_num)

theorem vanishes (h : SymmetricThree T) (hm : ∀ a b, T a b ∈ L)
    (hi : Irreducible L) (hl : CommutatorClosed L) (hj : ComplexLinear L J)
    (m : Hermitian G J) (ht : QuadraticTest L)
    (hu : u ≠ 0) (hy : y ≠ 0) (he : ∀ B ∈ L, G y (B u) = 0)
    (he' : ∀ B ∈ L, G y (J (B u)) = 0) (a b : V) : T a b = 0 :=
  h.polarize (cubic_vanishes hi hl hj m ht hu hy he he' (h.prolong hm)) a b

end SymmetricThree

end AncientKRF.Holonomy
end
