import KRFRank.ProlongRigidity

/-! # Quadratics from symmetric bilinear operators -/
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

def quadratic (T : V →L[ℝ] EndV) (x : V) := T x x

variable {T : V →L[ℝ] V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem quadratic_df (ht : ∀ a b, T a b = T b a) (x : V) :
    df (quadratic T) x = (2:ℝ) • T x := by
  unfold quadratic
  change df (fun x => T x (id x)) x = _
  rw [(T.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv]
  ext y
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply,id,two_smul,ht y x]

omit [FiniteDimensional ℝ V] in
theorem quadratic_second (ht : ∀ a b, T a b = T b a) (x y : V) :
    df (df (quadratic T)) x y y = (2:ℝ) • T y y := by
  rw [show df (quadratic T) = (2:ℝ) • (T : V → EndV) from funext (quadratic_df ht)]
  rw [(T.hasFDerivAt.const_smul (2:ℝ)).fderiv]
  rfl

omit [FiniteDimensional ℝ V] in
theorem quadratic_prolong (ht : ∀ a b, T a b = T b a) (hm : ∀ a, T a ∈ L) :
    Prolong L 1 (quadratic T) where
  smooth := (T.contDiff.clm_apply contDiff_id)
  mem x := by rw [quadratic_df ht]; exact L.smul_mem _ (hm _)
  euler x := by rw [quadratic_df ht,smul_apply,Nat.cast_one,one_add_one_eq_two]; rfl

omit [FiniteDimensional ℝ V] in
theorem quadratic_test (h : ∀ y : V, y ≠ 0 → ∃ T : V →L[ℝ] EndV,
    (∀ a b, T a b = T b a) ∧ (∀ a, T a ∈ L) ∧ T y y ≠ 0) : QuadraticTest L := by
  intro y hy
  obtain ⟨T,ht,hm,hn⟩ := h y hy
  refine ⟨_,quadratic_prolong ht hm,fun x => ?_⟩
  rw [quadratic_second ht]
  exact smul_ne_zero (by norm_num) hn

end AncientKRF.Holonomy
end
