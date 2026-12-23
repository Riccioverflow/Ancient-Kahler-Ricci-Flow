import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-! # Homogeneous vector fields with differential in a linear space of endomorphisms -/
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

def CommutatorClosed (L : Submodule ℝ EndV) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A.comp B - B.comp A ∈ L

/-- Order d corresponds to vector fields of degree d+1. -/
structure Prolong (L : Submodule ℝ EndV) (d : ℕ) (P : V → V) : Prop where
  smooth : ContDiff ℝ ∞ P
  mem : ∀ x, df P x ∈ L
  euler : ∀ x, df P x x = ((d:ℝ)+1) • P x

def direction (P : V → V) (u x : V) : V := df P x u

def commutator (P Q : V → V) (x : V) : V := df P x (Q x) - df Q x (P x)

namespace Prolong

variable (h : Prolong L d P)
include h

omit [FiniteDimensional ℝ V] in
theorem first (x : V) : HasFDerivAt P (df P x) x :=
  (h.smooth.differentiable (by simp) x).hasFDerivAt

omit [FiniteDimensional ℝ V] in
theorem smooth_df : ContDiff ℝ ∞ (df P) :=
  h.smooth.fderiv_right (by simp)

omit [FiniteDimensional ℝ V] in
theorem second (x : V) : HasFDerivAt (df P) (df (df P) x) x :=
  (h.smooth_df.differentiable (by simp) x).hasFDerivAt

omit [FiniteDimensional ℝ V] in
theorem symm (x u v : V) : df (df P) x u v = df (df P) x v u :=
  h.smooth.contDiffAt.isSymmSndFDerivAt (by simp) u v

omit [FiniteDimensional ℝ V] in
theorem direction_df (x u : V) : df (direction P u) x = df (df P) x u := by
  unfold direction
  rw [((h.second x).clm_apply (hasFDerivAt_const u x (𝕜 := ℝ))).fderiv]
  ext v
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    zero_apply,ContinuousLinearMap.flip_apply,map_zero,zero_add]
  exact h.symm x v u

theorem second_mem (x u : V) : df (df P) x u ∈ L := by
  have he := ((h.second x).hasLineDerivAt (v := u)).tendsto_slope_zero
  apply L.isClosed_of_finiteDimensional.mem_of_tendsto he
  filter_upwards with t
  exact L.smul_mem _ (L.sub_mem (h.mem _) (h.mem _))

omit [FiniteDimensional ℝ V] in
theorem second_euler (x u : V) : df (df P) x u x = (d:ℝ) • df P x u := by
  have he := (h.second x).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have he' : (fun y => df P y (id y)) = fun y => ((d:ℝ)+1) • P y := funext h.euler
  rw [he'] at he
  have hf := DFunLike.congr_fun (he.unique ((h.first x).const_smul ((d:ℝ)+1))) u
  simp only [add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,smul_apply,
    id,add_smul,one_smul] at hf
  exact add_left_cancel (hf.trans (add_comm _ _))

end Prolong

theorem Prolong.lower (h : Prolong L (d+1) P) (u : V) : Prolong L d (direction P u) where
  smooth := h.smooth_df.clm_apply contDiff_const
  mem x := by rw [h.direction_df]; exact h.second_mem x u
  euler x := by rw [h.direction_df,h.second_euler,Nat.cast_add,Nat.cast_one]; rfl

end AncientKRF.Holonomy
end
