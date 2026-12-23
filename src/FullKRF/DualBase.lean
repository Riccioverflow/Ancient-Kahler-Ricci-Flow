import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FunProp

/-! # Compact convex base of the dual of a cone with an order unit -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

def cone (L : Set D) (T : X) : Prop := ∀ l ∈ L, 0 ≤ l T

structure UnitPoint (L : Set D) (S : X) : Prop where
  mem : cone L S
  dom : ∀ T : X, ∃ r : ℝ, cone L (r • S - T)

def base (L : Set D) (S : X) : Set D :=
  {p | p S = 1 ∧ ∀ T : X, cone L T → 0 ≤ p T}

theorem closed (L : Set D) (S : X) : IsClosed (base L S) := by
  have he : base L S = {p : D | p S = 1} ∩
      (⋂ T : X, ⋂ _ : cone L T, {p : D | 0 ≤ p T}) := by
    ext p
    simp only [base,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [he]
  exact (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))

theorem convex (L : Set D) (S : X) : Convex ℝ (base L S) := by
  intro p hp q hq a b ha hb hab
  constructor
  · rw [add_apply,smul_apply,smul_apply,
      hp.1,hq.1,smul_eq_mul,smul_eq_mul,mul_one,mul_one,hab]
  intro T hT
  exact add_nonneg (mul_nonneg ha (hp.2 T hT)) (mul_nonneg hb (hq.2 T hT))

theorem UnitPoint.upper (h : UnitPoint L S) (T : X) :
    ∃ r : ℝ, ∀ p ∈ base L S, p T ≤ r := by
  obtain ⟨r,hr⟩ := h.dom T
  refine ⟨r,fun p hp => ?_⟩
  have hh := hp.2 _ hr
  rwa [map_sub,map_smul,smul_eq_mul,hp.1,mul_one,sub_nonneg] at hh

theorem UnitPoint.bound [FiniteDimensional ℝ X] (h : UnitPoint L S) :
    ∃ r : ℝ, ∀ p ∈ base L S, ‖p‖ ≤ r := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ _
  have hh (T : X) : ∃ r : ℝ, ∀ p : base L S, ‖p.val T‖ ≤ r := by
    obtain ⟨a,ha⟩ := h.upper T
    obtain ⟨b,hb⟩ := h.upper (-T)
    refine ⟨max a b,fun p => ?_⟩
    rw [Real.norm_eq_abs,abs_le]
    have hl := hb p.val p.property
    rw [map_neg] at hl
    exact ⟨neg_le.mp (hl.trans (le_max_right a b)),
      (ha p.val p.property).trans (le_max_left a b)⟩
  obtain ⟨r,hr⟩ := banach_steinhaus (g := fun p : base L S => p.val) hh
  exact ⟨r,fun p hp => hr ⟨p,hp⟩⟩

theorem UnitPoint.compact [FiniteDimensional ℝ X] (h : UnitPoint L S) :
    IsCompact (base L S) := by
  let : ProperSpace (X →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  obtain ⟨r,hr⟩ := h.bound
  exact (isCompact_closedBall (0 : D) r).of_isClosed_subset (closed _ _) fun p hp => by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hr p hp

end DualSlice

end Paper
end AncientKRF
end
