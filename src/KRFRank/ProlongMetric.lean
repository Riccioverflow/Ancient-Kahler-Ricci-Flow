import KRFRank.ProlongEuler
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.Analysis.Real.Sqrt

/-! # Homogeneous maxima for an auxiliary Hermitian metric -/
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

structure Hermitian (G : Form) (J : EndV) : Prop where
  symm : ∀ p q, G p q = G q p
  pos : ∀ p, p ≠ 0 → 0 < G p p
  square : ∀ p, J (J p) = -p
  orth : ∀ p q, G (J p) (J q) = G p q

namespace Hermitian
variable (m : Hermitian G J)
include m

omit [FiniteDimensional ℝ V] in
theorem nonneg (x : V) : 0 ≤ G x x := by
  by_cases hz : x = 0
  · simp [hz]
  exact (m.pos _ hz).le

omit [FiniteDimensional ℝ V] in
theorem unit (hx : x ≠ 0) : ∃ a : ℝ, 0 < a ∧ G (a • x) (a • x) = 1 := by
  have hh := m.pos _ hx
  refine ⟨(Real.sqrt (G x x))⁻¹,by positivity,?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,inv_pow,Real.sq_sqrt hh.le,inv_mul_cancel₀ hh.ne']

theorem lower : ∃ c : ℝ, 0 < c ∧ ∀ x : V, c * ‖x‖^2 ≤ G x x := by
  by_cases h : (Metric.sphere (0:V) 1).Nonempty
  · have hc : Continuous (fun x => G x x) := G.continuous.clm_apply continuous_id
    obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:V) 1).exists_isMinOn h hc.continuousOn
    refine ⟨G x x,m.pos x (by intro hh; simp [hh] at hx),?_⟩
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have hy' := norm_pos_iff.mpr hy
    have he : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : V) 1 := by
      simp [norm_smul,hy'.ne']
    have hi := hm he
    simp only [mem_ofPred_eq,map_smul,smul_apply,smul_eq_mul] at hi
    rw [← mul_assoc,← sq,inv_pow,
      ← div_eq_inv_mul] at hi
    exact (le_div_iff₀ (by positivity)).mp hi
  refine ⟨1,zero_lt_one,fun y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  exact (h ⟨‖y‖⁻¹ • y,by simp [norm_smul,hy]⟩).elim

theorem compact : IsCompact {x | G x x = 1} := by
  obtain ⟨c,hc,hb⟩ := m.lower
  refine (isCompact_closedBall (0 : V) (Real.sqrt (1/c))).of_isClosed_subset
    (isClosed_eq (G.continuous.clm_apply continuous_id) continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc,mul_comm]
  exact (hb x).trans (le_of_eq hx)

end Hermitian

end AncientKRF.Holonomy
end
