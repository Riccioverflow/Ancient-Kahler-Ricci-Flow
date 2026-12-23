import KRFRank.Prolongation

/-! # The bracket adds orders of prolongations -/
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

omit [FiniteDimensional ℝ V] in
theorem apply_df (h : Prolong L d P) (k : Prolong L r Q) (x : V) :
    df (fun y => df P y (Q y)) x = (df P x).comp (df Q x) + df (df P) x (Q x) := by
  rw [((h.second x).clm_apply (k.first x)).fderiv]
  ext v
  simp only [add_apply,ContinuousLinearMap.flip_apply]
  rw [h.symm x v]

omit [FiniteDimensional ℝ V] in
theorem commute_df (h : Prolong L d P) (k : Prolong L r Q) (x : V) :
    df (commutator P Q) x =
      ((df P x).comp (df Q x) - (df Q x).comp (df P x)) +
      (df (df P) x (Q x) - df (df Q) x (P x)) := by
  change df ((fun y => df P y (Q y)) - fun y => df Q y (P y)) x = _
  rw [fderiv_sub ((h.second x).clm_apply (k.first x)).differentiableAt
    ((k.second x).clm_apply (h.first x)).differentiableAt,h.apply_df k,k.apply_df h]
  abel

theorem bracket (h : Prolong L d P) (k : Prolong L r Q) (hl : CommutatorClosed L) :
    Prolong L (d+r) (commutator P Q) where
  smooth := (h.smooth_df.clm_apply k.smooth).sub (k.smooth_df.clm_apply h.smooth)
  mem x := by
    rw [h.commute_df k]
    exact L.add_mem (hl _ (h.mem x) _ (k.mem x))
      (L.sub_mem (h.second_mem x _) (k.second_mem x _))
  euler x := by
    rw [h.commute_df k]
    simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,k.euler,h.euler,
      map_smul,h.second_euler,k.second_euler,Nat.cast_add,commutator]
    module

omit [FiniteDimensional ℝ V] in
theorem commute_identity (h : Prolong L d P) (k : Prolong L r Q)
    (he : ∀ x, commutator P Q x = 0) (x v : V) :
    df P x (df Q x v) - df Q x (df P x v) +
      (df (df P) x (Q x) v - df (df Q) x (P x) v) = 0 := by
  have ha : df (commutator P Q) x = 0 := by
    rw [show commutator P Q = fun _ => 0 from funext he,fderiv_const_apply]
  rw [h.commute_df k] at ha
  exact DFunLike.congr_fun ha v

end Prolong

end AncientKRF.Holonomy
end
