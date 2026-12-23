import FullKRF.PicDet
import FullKRF.PicPhase

/-! # The mixed Hamilton reaction at a nondegenerate support plane -/
noncomputable section
namespace AncientKRF.Paper.Isotropic
open Matrix
open scoped ComplexOrder ComplexConjugate
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

open Filter Topology
namespace Form
variable {R : Form ι} {α : ℝ} {z w : Vec ι}

def Supports (R : Form ι) (α : ℝ) := ∀ z w, 0 ≤ R.sec z w + α * ‖det z w‖

theorem mixed_nonneg (h : R.Supports α) (hα : 0 ≤ α)
    (hz : R.sec z w + α * ‖det z w‖ = 0) (hd : det z w ≠ 0)
    (a b : Vec ι) (ha : z ⬝ᵥ a = 0) (hb : w ⬝ᵥ b = 0)
    (hc : z ⬝ᵥ b + w ⬝ᵥ a = 0) : 0 ≤ (R.mixed z w a b).re := by
  let K := 2*‖detCross z w a b‖^2/‖det z w‖ + 4*‖det a b‖
  let f := R.varying z w a b
  let D := fun s : ℂ => ‖det (z+s • a) (w+s • b)‖
  have hl (s : ℂ) : 0 ≤ f s + α * D s := h _ _
  let F := fun t : ℝ => 4 * (R.mixed z w a b).re + t^2 * (4 * R.sec a b + α * K)
  have hF (t : ℝ) (ht : 0 < t) : 0 ≤ F t := by
    apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos ht)
    have hD : D t + D (-t) + D (Complex.I*t) + D (-(Complex.I*t)) ≤
        4*‖det z w‖ + t^4 * K := area_bound ha hb hc hd t
    have hf : f t + f (-t) + f (Complex.I*t) + f (-(Complex.I*t)) =
        4 * R.sec z w + 4 * t^2 * (R.mixed z w a b).re + 4 * t^4 * R.sec a b :=
      R.phase z w a b t
    unfold F
    linear_combination hl t + hl (-t) + hl (Complex.I*t) + hl (-(Complex.I*t)) +
      mul_le_mul_of_nonneg_left hD hα + hf + 4 * hz
  have h₀ : 0 ≤ F 0 := ge_of_tendsto
    (show ContinuousWithinAt F (Set.Ioi 0) 0 from
      (show Continuous F by unfold F; fun_prop).continuousWithinAt)
    (eventually_mem_nhdsWithin.mono (fun _ ht => hF _ ht))
  simp only [F,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero] at h₀
  linarith only [h₀]

theorem sharp_contact [DecidableEq ι] (h : R.Supports α) (hα : 0 ≤ α)
    (hz : R.sec z w + α * ‖det z w‖ = 0) (hd : det z w ≠ 0) :
    0 ≤ sharp (R.gram z w) :=
  R.sharp_of_mixed z w (mixed_nonneg h hα hz hd)

end Form

end AncientKRF.Paper.Isotropic
end
