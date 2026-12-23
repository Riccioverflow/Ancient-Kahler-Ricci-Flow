import KRFRank.SmoothRoot
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Smooth approximations of the truncated square with a double zero -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {ε : ℝ}

def radius (ε u : ℝ) := Real.sqrt (u^2 + ε)

theorem radius_pos (he : 0 < ε) (u : ℝ) : 0 < radius ε u := by
  unfold radius
  positivity

theorem radius_sq (he : 0 < ε) (u : ℝ) : radius ε u ^ 2 = u^2 + ε :=
  Real.sq_sqrt (by positivity)

theorem radius_smooth (he : 0 < ε) : ContDiff ℝ ∞ (radius ε) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => by
    change x^2 + ε ≠ 0
    positivity)

/-- Remainder after subtraction of the tangent, with the quadratic part included. -/
def squareRest (ε v u : ℝ) :=
  (u-v)^2 + u * radius ε u - v * radius ε v -
    (u-v) * (radius ε v + v^2 / radius ε v)

theorem squareRest_smooth (he : 0 < ε) (v : ℝ) : ContDiff ℝ ∞ (squareRest ε v) := by
  have hh := radius_smooth he
  unfold squareRest
  fun_prop

theorem radius_sub (he : 0 < ε) (u v : ℝ) :
    radius ε u - radius ε v = (u-v)*(u+v)/(radius ε u + radius ε v) := by
  apply (eq_div_iff (add_pos (radius_pos he u) (radius_pos he v)).ne').mpr
  linear_combination radius_sq he u - radius_sq he v

theorem squareRest_root (he : 0 < ε) (v : ℝ) : SmoothRoot (squareRest ε v) v 2 := by
  let A := fun u => radius ε u + radius ε v
  have hp (u) : 0 < A u := add_pos (radius_pos he u) (radius_pos he v)
  have hh : ContDiff ℝ ∞ A := (radius_smooth he).add contDiff_const
  have hv := radius_pos he v
  refine ⟨fun u => 1 + (u+2*v)/A u - v^2*(u+v)/(radius ε v * A u^2),?_,?_⟩
  · have h₁ (u) := (hp u).ne'
    have h₂ (u) : radius ε v * A u^2 ≠ 0 := mul_ne_zero hv.ne' (pow_ne_zero 2 (h₁ u))
    fun_prop (disch := assumption)
  intro u
  have heq : radius ε u - radius ε v = (u-v)*(u+v)/A u := radius_sub he u v
  calc
    _ = (u-v)^2 + u*(radius ε u - radius ε v) - (u-v)*(v^2 / radius ε v) := by
      unfold squareRest
      ring
    _ = (u-v)^2 * (1+(u+2*v)/A u) -
        (u-v)*v^2*(radius ε u - radius ε v)/(radius ε v * A u) := by
      nth_rw 1 [heq]
      have h₀ := hp u
      field_simp
      unfold A
      ring
    _ = _ := by
      rw [heq]
      have h₀ := hp u
      field_simp

end AncientKRF.Soliton.Newton
end
