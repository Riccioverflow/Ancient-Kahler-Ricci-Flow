import KRFRank.ProlongRigidity
import Mathlib.Tactic.NoncommRing

/-! # The largest part of a space of operators normalizing that space -/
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

def normalPart (L : Submodule ℝ EndV) : Submodule ℝ EndV where
  carrier := {A | A ∈ L ∧ ∀ B ∈ L, A * B - B * A ∈ L}
  zero_mem' := ⟨L.zero_mem,by simp⟩
  add_mem' := by
    rintro A B ⟨ha,h₁⟩ ⟨hb,h₂⟩
    refine ⟨L.add_mem ha hb,fun C hc => ?_⟩
    rw [add_mul,mul_add,add_sub_add_comm]
    exact L.add_mem (h₁ C hc) (h₂ C hc)
  smul_mem' := by
    rintro t A ⟨ha,h₁⟩
    refine ⟨L.smul_mem t ha,fun B hb => ?_⟩
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact L.smul_mem t (h₁ B hb)

omit [FiniteDimensional ℝ V]

theorem normalPart_le : normalPart L ≤ L := fun _ ha => ha.1

theorem normalPart_bracket (L : Submodule ℝ EndV) :
    CommutatorClosed (normalPart L) := by
  rintro A ⟨ha,h₁⟩ B ⟨hb,h₂⟩
  change A * B - B * A ∈ normalPart L
  refine ⟨h₁ B hb,fun C hc => ?_⟩
  have he : (A * B - B * A) * C - C * (A * B - B * A) =
      (A * (B * C - C * B) - (B * C - C * B) * A) -
      (B * (A * C - C * A) - (A * C - C * A) * B) := by noncomm_ring
  rw [he]
  exact L.sub_mem (h₁ _ (h₂ C hc)) (h₂ _ (h₁ C hc))

theorem normalPart_complex (hj : ComplexLinear L J) :
    ComplexLinear (normalPart L) J := fun _ ha => hj _ (normalPart_le ha)

theorem normalPart_turn (hj : ComplexLinear L J) (hc : ∀ A ∈ L, J * A ∈ L) :
    ∀ A ∈ normalPart L, J * A ∈ normalPart L := by
  rintro A ⟨ha,h₁⟩
  refine ⟨hc _ ha,fun B hb => ?_⟩
  have he : B * J = J * B := by ext z; exact hj B hb z
  rw [← mul_assoc B J A,he,mul_assoc,mul_assoc,← mul_sub]
  exact hc _ (h₁ B hb)

end AncientKRF.Holonomy
end
