import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # An injective first derivative isolates a point in its fiber -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000


open Filter Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]

theorem isolated_fiber {f : E → F} {x : E} {L : E →L[ℝ] F}
    (hd : HasFDerivAt f L x) (hi : Injective L) :
    ∀ᶠ y in 𝓝 x, f y = f x → y = x := by
  obtain ⟨K,hK,hb⟩ := L.toLinearMap.injective_iff_antilipschitz.mp hi
  have hk : 0 < (K:ℝ) := hK
  filter_upwards [hd.isLittleO.def (show 0 < 1 / (2 * (K:ℝ)) by positivity)] with y hy
  intro he
  have hl := hb.le_mul_dist (y-x) 0
  change dist (y-x) 0 ≤ K * dist (L (y-x)) (L 0) at hl
  rw [map_zero,dist_zero_right,dist_zero_right] at hl
  change ‖f y - f x - L (y-x)‖ ≤ _ * ‖y-x‖ at hy
  rw [he,sub_self,zero_sub,norm_neg,one_div,inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hy
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [hl,hy,norm_nonneg (y-x)]))


end AncientKRF.Paper.Smith
end
