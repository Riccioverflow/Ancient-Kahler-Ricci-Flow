import FullKRF.FiniteActions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Displacement coordinates for the orthogonal group of a finite dimensional normed space -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]


namespace Linear
local notation "EndV" => V →L[ℝ] V
local notation "O" => V ≃ₗᵢ[ℝ] V

def post (a : O) : (EndV) →ₗᵢ[ℝ] (EndV) where
  toFun x := (a : EndV).comp x
  map_add' := by intro x y; ext z; simp
  map_smul' := by intro r x; ext z; simp
  norm_map' := by intro x; simp

def pre (b : O) : (EndV) →ₗᵢ[ℝ] (EndV) where
  toFun x := x.comp (b : EndV)
  map_add' := by intro x y; ext z; rfl
  map_smul' := by intro r x; ext z; rfl
  norm_map' := by intro x; simp

variable (V) [FiniteDimensional ℝ V]

theorem compact_operators : IsCompact (range (fun a : O => (a : EndV))) := by
  have he : range (fun a : O => (a : EndV)) = {f : EndV | ∀ v, ‖f v‖ = ‖v‖} := by
    ext f
    constructor
    · rintro ⟨a,rfl⟩
      exact a.norm_map
    · intro h
      let L : V →ₗᵢ[ℝ] V := ⟨f.toLinearMap,h⟩
      exact ⟨L.toLinearIsometryEquiv rfl,rfl⟩
  rw [he]
  have hc : IsClosed {f : EndV | ∀ v, ‖f v‖ = ‖v‖} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) continuous_const
  let : ProperSpace (EndV) := FiniteDimensional.proper ℝ _
  apply (isCompact_closedBall (0 : EndV) 1).of_isClosed_subset hc
  intro f hf
  rw [Metric.mem_closedBall,dist_zero_right]
  exact f.opNorm_le_bound zero_le_one (fun v => by rw [hf v,one_mul])

def expansion : Expansion (O) (EndV) where
  D a := (a : EndV) - 1
  one := sub_self _
  faithful := by
    intro a b he
    have h : (a : EndV) = (b : EndV) := sub_left_inj.mp he
    exact LinearIsometryEquiv.ext fun v => DFunLike.congr_fun h v
  compact := by
    rw [show (fun a : O => (a : EndV) - 1) =
      (fun x : EndV => x - 1) ∘ (fun a : O => (a : EndV)) from rfl,range_comp]
    exact (compact_operators V).image (continuous_id.sub continuous_const)
  left := by
    intro a
    refine ⟨post a,fun x => ?_⟩
    change (a : EndV) * (x : EndV) - 1 = (a : EndV) - 1 + (a : EndV) * ((x : EndV) - 1)
    rw [mul_sub,mul_one]
    abel
  right := by
    intro b
    refine ⟨pre b,fun x => ?_⟩
    change (x : EndV) * (b : EndV) - 1 = (b : EndV) - 1 + ((x : EndV) - 1) * (b : EndV)
    rw [sub_mul,one_mul]
    abel
  error := by
    intro ε hε
    refine ⟨ε,hε,fun x y hy => ?_⟩
    have he : ((x*y : O) : EndV) - 1 - (((x : EndV) - 1) + ((y : EndV) - 1)) =
        ((x : EndV) - 1) * ((y : EndV) - 1) := by
      change (x : EndV) * (y : EndV) - 1 - _ = _
      rw [sub_mul,mul_sub,mul_one,one_mul]
      abel
    rw [he,mul_comm ε]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))

end Linear

end Conjugacy

end Paper
end AncientKRF
end
