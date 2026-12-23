import KRFRank.ProlongMetric
import KRFRank.ProlongTop

/-! # Normalization of an active prolongation at a unit vector -/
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

structure Peak (G : Form) (d : ℕ) (P : V → V) (x : V) : Prop where
  unit : G x x = 1
  value : G (P x) (P x) = 1
  bound : ∀ y, G (P y) (P y) ≤ (G y y)^(d+1)

omit [FiniteDimensional ℝ V] in
theorem Prolong.scale (h : Prolong L d P) (a : ℝ) :
    Prolong L d (a • P) where
  smooth := contDiff_const.smul h.smooth
  mem y := by rw [((h.first y).const_smul a).fderiv]; exact L.smul_mem a (h.mem y)
  euler y := by
    rw [((h.first y).const_smul a).fderiv,smul_apply,h.euler,smul_comm,Pi.smul_apply]

omit [FiniteDimensional ℝ V] in
theorem Hermitian.bound (m : Hermitian G J) (h : Prolong L d P)
    (hm : ∀ y, G y y = 1 → G (P y) (P y) ≤ 1) (y : V) :
    G (P y) (P y) ≤ (G y y)^(d+1) := by
  by_cases hy : y = 0
  · simp [hy,h.zero]
  obtain ⟨a,ha,he⟩ := m.unit hy
  have hb := hm _ he
  rw [h.radial y ha] at hb
  simp only [map_smul,smul_apply,smul_eq_mul] at hb he
  apply le_of_mul_le_mul_left _ (show 0 < a^(d+1) * a^(d+1) by positivity)
  rwa [mul_assoc,← mul_pow,← mul_pow,mul_assoc,he,one_pow]

theorem Active.peak (ha : Active L d) (m : Hermitian G J) :
    ∃ P x, Prolong L d P ∧ Peak G d P x := by
  obtain ⟨P,h,u,hu⟩ := ha
  obtain ⟨a,ha,he⟩ := m.unit (show u ≠ 0 by intro hz; rw [hz,h.zero] at hu; contradiction)
  have hc := h.smooth.continuous
  have hc' : Continuous (fun y => G (P y) (P y)) := (G.continuous.comp hc).clm_apply hc
  obtain ⟨x,hx,hm⟩ := m.compact.exists_isMaxOn ⟨a • u,he⟩ hc'.continuousOn
  have hn : P x ≠ 0 := by
    have hp := hm (show a • u ∈ {y | G y y = 1} from he)
    simp only [mem_ofPred_eq] at hp
    have hh := m.pos _ (show P (a • u) ≠ 0 by
      rw [h.radial u ha]
      exact smul_ne_zero (pow_ne_zero _ ha.ne') hu)
    intro hz
    simp only [hz,map_zero] at hp
    exact hh.not_ge hp
  obtain ⟨b,hb,hb'⟩ := m.unit hn
  refine ⟨_,x,h.scale b,hx,hb',m.bound (h.scale b) ?_⟩
  intro y hy
  simp only [Pi.smul_apply]
  rw [← hb']
  simp only [map_smul,smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hm hy) hb.le) hb.le

end AncientKRF.Holonomy
end
