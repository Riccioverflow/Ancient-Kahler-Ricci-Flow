import KRFSphere.CauchyPole
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! # A partition of unity for the two sphere coordinates -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000


def cut : ContDiffBump (0:ℂ) := ⟨1,4,by norm_num,by norm_num⟩

def other (w : ℂ) : ℝ := if w = 0 then 1 else 1 - cut (invChart w)

theorem other_zero : other 0 = 1 := by simp [other]

theorem other_compact : HasCompactSupport other := by
  refine exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall (0:ℂ) 4,isCompact_closedBall _ _,fun w hw => ?_⟩
  rw [mem_closedBall_zero_iff,not_le] at hw
  have hh : 0 < ‖w‖ := by linarith
  have he : invChart w ∈ closedBall (0:ℂ) cut.rIn := by
    rw [mem_closedBall_zero_iff,invChart,norm_div,div_le_iff₀ hh]
    simpa [cut] using hw.le
  rw [other,ite_eq_right (norm_pos_iff.mp hh),cut.one_of_mem_closedBall he,sub_self]

theorem other_smooth : ContDiff ℝ ∞ other := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 4/4)] with w hw
    by_cases h : w = 0
    · rw [h,other_zero]
    have he : cut.rOut ≤ dist (invChart w) 0 := by
      rw [dist_zero_right]
      exact invChart_large (by norm_num : (0:ℝ) < 4) h hw
    rw [other,ite_eq_right h,cut.zero_of_le_dist he,sub_zero]
  have hh : ContDiffAt ℝ ∞ (fun w => 1 - cut (invChart w)) z :=
    contDiffAt_const.sub (cut.contDiffAt.comp z (invChart_smooth hz))
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  rw [other,ite_eq_right hw]

theorem cut_partition {w : ℂ} (hw : w ≠ 0) : cut w + other (invChart w) = 1 := by
  rw [other,ite_eq_right (invChart_ne hw),invChart_invChart hw]
  ring

end AncientKRF.Sphere.Dolbeault
end
