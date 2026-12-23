import KRFSphere.DbarTwist
import Mathlib.Analysis.Complex.AbsMax

/-! # Supremum bound for the two patches of the normal solution -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {A : ℝ} {g : ℂ → F}

omit [CompleteSpace F] in
theorem solve_disk_bound (hf : Continuous f) (hs : Function.support f ⊆ closedBall (0:ℂ) 4)
    (ha : 0 ≤ A) (hb : ∀ z, ‖f z‖ ≤ A) {z : ℂ} (hz : ‖z‖ ≤ 4) :
    ‖solve f z‖ ≤ 16*A := by
  have h4 : (0:ℝ) < 4 := by norm_num
  let u : C(closedBall (0:ℂ) 4, F) := ⟨fun w => f w,hf.comp continuous_subtype_val⟩
  have h : ‖u‖ ≤ A := (ContinuousMap.norm_le _ ha).mpr fun w => hb w
  have h' := (cauchyLinearMap 0 4 h4 u).norm_coe_le_norm
    ⟨z,mem_closedBall_zero_iff.mpr hz⟩
  rw [solve_disk hf hs]
  apply h'.trans
  apply (norm_cauchyLinearMap_le 0 4 h4 u).trans
  norm_num
  linarith

theorem pole_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : Function.support f ⊆ closedBall (0:ℂ) 4)
    (ha : 0 ≤ A) (hb : ∀ z, ‖f z‖ ≤ A) (hg : ContDiff ℝ ∞ g)
    (hd : DifferentiableAt ℂ g 0) (he : ∀ z, z ≠ 0 → g z = solve f (invChart z)) :
    ∀ z, ‖g z‖ ≤ 16*A := by
  have hl (w : ℂ) (hw : 1 ≤ ‖w‖) : ‖g w‖ ≤ 16*A := by
    have hw' := zero_lt_one.trans_le hw
    rw [he _ (norm_pos_iff.mp hw')]
    apply solve_disk_bound hf.continuous hs ha hb
    rw [invChart,norm_div,div_le_iff₀ hw']
    norm_num
    linarith
  have hs' : DiffContOnCl ℂ g (ball (0:ℂ) 1) := by
    refine ⟨?_,hg.continuous.continuousOn⟩
    intro z hz
    by_cases h : z = 0
    · subst z
      exact hd.differentiableWithinAt
    have h1 : 4 < ‖invChart z‖ := by
      rw [invChart,norm_div,lt_div_iff₀ (norm_pos_iff.mpr h)]
      norm_num
      linarith [mem_ball_zero_iff.mp hz]
    have h0 : f (invChart z) = 0 := by
      by_contra hn
      exact h1.not_ge (mem_closedBall_zero_iff.mp (hs hn))
    have h2 : DifferentiableAt ℂ (solve f) (invChart z) :=
      (complex_iff ((smooth_solve hf hc).differentiable (by decide) _)).mpr
        (by rw [dbar_solve hf hc,h0])
    exact ((h2.comp z (invChart_hasDeriv h).differentiableAt).congr_of_eventuallyEq
      ((eventually_ne_nhds h).mono he)).differentiableWithinAt
  intro z
  rcases le_or_gt 1 ‖z‖ with hz|hz
  · exact hl z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hs' _
    (subset_closure (mem_ball_zero_iff.mpr hz))
  intro w hw
  rw [frontier_ball _ one_ne_zero,mem_sphere_zero_iff_norm] at hw
  exact hl w hw.ge

theorem normal_piece (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ closedBall (0:ℂ) 4)
    (ha : 0 ≤ A) (hb : ∀ z, ‖f z‖ ≤ A) :
    ∃ u v : ℂ → F, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧ Matches (fun _ => 1) u v ∧
      dbar u = f ∧ dbar v 0 = 0 ∧ (∀ z, ‖u z‖ ≤ 16*A) ∧ (∀ z, ‖v z‖ ≤ 16*A) := by
  have hc : HasCompactSupport f := exists_compact_iff_hasCompactSupport.mp
    ⟨_,isCompact_closedBall _ _,fun z hz => not_ne_iff.mp (mt (@hs z) hz)⟩
  obtain ⟨v,hv,hd,he⟩ := extend_solve hf hc
  have he' : Matches (fun _ => 1) (solve f) v :=
    fun z hz => by rw [he z hz,one_smul]
  have h := pole_bound hf hc hs ha hb hv hd he
  refine ⟨_,_,smooth_solve hf hc,hv,he',dbar_solve hf hc,
    (complex_iff (hv.differentiable (by decide) 0)).mp hd,?_,h⟩
  intro z
  by_cases hz : z = 0
  · exact solve_disk_bound hf.continuous hs ha hb (by simp [hz])
  rw [he'.flip normal_weight.inverse z hz,one_smul]
  exact h _

end AncientKRF.Sphere.Dolbeault
end
