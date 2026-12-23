import FullKRF.MotionFamily
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Cancellation of the first derivative in a rectangular difference -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Metric
variable {X : Type*} [MetricSpace X]


open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_mixed {K : E × E → ℝ} {x y : E}
    (hc : ContDiffAt ℝ ∞ K (x,y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : (E × E) × E × E in 𝓝 ((x,x),y,y),
      |(K (p.1.1,p.2.2) - K (p.1.1,p.2.1)) - (K (p.1.2,p.2.2) - K (p.1.2,p.2.1))| ≤
        ε * dist p.2.2 p.2.1 := by
  have h := (hc.hasStrictFDerivAt_fderiv (by simp)).isLittleO.def (half_pos hε)
  have ha : Continuous (fun p : (E × E) × E × E => ((p.1.1,p.2.2),(p.1.1,p.2.1))) := by fun_prop
  have hb : Continuous (fun p : (E × E) × E × E => ((p.1.2,p.2.2),(p.1.2,p.2.1))) := by fun_prop
  filter_upwards [ha.continuousAt (x := ((x,x),y,y)) |>.eventually h,
    hb.continuousAt (x := ((x,x),y,y)) |>.eventually h] with p h₁ h₂
  rcases p with ⟨⟨a,b⟩,c,d⟩
  have he (z : E) : (z,d) - (z,c) = (0,d-c) := Prod.ext (sub_self _) rfl
  have hn : ‖((0:E),d-c)‖ = dist d c := by
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),dist_eq_norm]
  simp only [he,hn,Real.norm_eq_abs] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

end Motion

end Conjugacy

end Paper
end AncientKRF
end
