import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic

/-! # Bounded-above subharmonic functions on the complex plane -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere
set_option maxHeartbeats 1000000

/-- Compare with ε log |w-x| on an annulus. The coefficient is chosen
using only a possible strict inequality u x < u z. -/
theorem subharmonic_le {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hl : ∀ z, 0 ≤ Laplacian.laplacian u z)
    {B : ℝ} (hb : ∀ z, u z ≤ B) (x z : ℂ) : u z ≤ u x := by
  by_contra! hx
  obtain ⟨c,hxc,hcz⟩ := exists_between hx
  obtain ⟨r,hr,hsmall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hu.continuous.continuousAt.preimage_mem_nhds (gt_mem_nhds hxc))
  have hlow (w : ℂ) (hw : dist w x ≤ r) : u w < c :=
    hsmall (Metric.mem_closedBall.mpr hw)
  have hz : r < dist z x := by
    by_contra! h
    exact (hlow z h).asymm hcz
  let δ := (u z - c) / (Real.log (dist z x) - Real.log r + 1)
  have hden : 0 < Real.log (dist z x) - Real.log r + 1 := by
    linarith [Real.log_lt_log hr hz]
  have hd : 0 < δ := div_pos (sub_pos.mpr hcz) hden
  let C := c - δ * Real.log r
  let R := dist z x + Real.exp ((B-C)/δ)
  let s := {w : ℂ | r < dist w x ∧ dist w x < R}
  have ho : IsOpen s := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
  have hcl : closure s ⊆ {w : ℂ | r ≤ dist w x ∧ dist w x ≤ R} :=
    closure_minimal (fun _ hw => ⟨hw.1.le,hw.2.le⟩)
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const))
  have hco : IsCompact (closure s) :=
    (isCompact_closedBall x R).of_isClosed_subset isClosed_closure
      (fun _ hw => Metric.mem_closedBall.mpr (hcl hw).2)
  let f := fun w : ℂ => Real.log (dist w x)
  have hh (w : ℂ) (hw : w ∈ closure s) : HarmonicAt (δ • f) w := by
    have hn : w - x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hr.trans_le (hcl hw).1))
    have he : HarmonicAt (fun y : ℂ => Real.log ‖y - x‖) w :=
      (show AnalyticAt ℂ (fun y : ℂ => y - x) w by fun_prop).harmonicAt_log_norm hn
    have hf : HarmonicAt f w := by simpa only [f,dist_eq_norm] using he
    exact hf.const_smul
  have H : ∀ w ∈ closure s, (u - δ • f) w ≤ C := by
    apply le_of_laplacian_nonneg_of_le_frontier hco
    · exact (show ContinuousOn (u - δ • f) (closure s) from
        fun w hw => (hu.contDiffAt.sub (hh w hw).1).continuousAt.continuousWithinAt).upperSemicontinuousOn
    · exact fun w hw => hu.contDiffAt.sub (hh w (subset_closure (interior_subset hw))).1
    · intro w hw
      have ha := hh w (subset_closure (interior_subset hw))
      rw [hu.contDiffAt.laplacian_sub ha.1,ha.2.eq_of_nhds,Pi.zero_apply,sub_zero]
      exact hl w
    · intro w hw
      have hn : w ∉ s := by rw [← ho.interior_eq]; exact hw.2
      change u w - δ * Real.log (dist w x) ≤ C
      by_cases hi : dist w x ≤ r
      · have he := le_antisymm hi (hcl hw.1).1
        rw [he]
        exact sub_le_sub (hlow w hi).le le_rfl
      have hR : R ≤ dist w x := le_of_not_gt fun ha => hn ⟨lt_of_not_ge hi,ha⟩
      have he : Real.exp ((B-C)/δ) ≤ dist w x :=
        le_trans (le_add_of_nonneg_left dist_nonneg) hR
      have hl' := (div_le_iff₀ hd).mp ((Real.le_log_iff_exp_le (hr.trans_le (hcl hw.1).1)).mpr he)
      linarith [hb w]
  have hz' : z ∈ s := ⟨hz,lt_add_of_pos_right _ (Real.exp_pos _)⟩
  have h := H z (subset_closure hz')
  change u z - δ * Real.log (dist z x) ≤ c - δ * Real.log r at h
  have he : δ * (Real.log (dist z x) - Real.log r + 1) = u z - c :=
    div_mul_cancel₀ _ hden.ne'
  linarith

end AncientKRF.Sphere
end
