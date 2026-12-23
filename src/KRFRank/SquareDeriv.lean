import KRFRank.SquareRest

/-! # First three derivatives of the Taylor remainder -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {ε : ℝ}

theorem radius_deriv (he : 0 < ε) (u : ℝ) :
    HasDerivAt (radius ε) (u / radius ε u) u := by
  have hh : HasDerivAt (fun z : ℝ => z^2+ε) (2*u) u := by
    simpa using ((hasDerivAt_id' u).pow 2).add_const ε
  convert hh.sqrt (by positivity) using 1
  · rfl
  change u / radius ε u = 2*u/(2*radius ε u)
  have := radius_pos he u
  field_simp

theorem ratio_deriv (he : 0 < ε) (u : ℝ) :
    HasDerivAt (fun z => z / radius ε z) (ε / radius ε u ^ 3) u := by
  have hp := radius_pos he u
  convert (hasDerivAt_id' u).div (radius_deriv he u) hp.ne' using 1
  field_simp
  nlinarith only [radius_sq he u]

theorem ratio_second (he : 0 < ε) (u : ℝ) :
    HasDerivAt (fun z => ε / radius ε z ^ 3) (-3*ε*u / radius ε u ^ 5) u := by
  have hp := radius_pos he u
  convert (hasDerivAt_const u ε).div ((radius_deriv he u).pow 3) (pow_ne_zero _ hp.ne') using 1
  norm_num
  field_simp

def squareD (ε v u : ℝ) := 2*(u-v) + (radius ε u + u*(u/radius ε u)) -
  (radius ε v + v^2/radius ε v)

def squareDD (ε u : ℝ) := 2 + (2*(u/radius ε u) + u*(ε/radius ε u^3))

theorem squareRest_deriv (he : 0 < ε) (v u : ℝ) :
    HasDerivAt (squareRest ε v) (squareD ε v u) u := by
  have hh := (hasDerivAt_id' u).sub_const v
  convert ((((hh.pow 2).add ((hasDerivAt_id' u).mul (radius_deriv he u))).sub_const
    (v*radius ε v)).sub (hh.mul_const (radius ε v + v^2/radius ε v))) using 1
  · rfl
  unfold squareD
  norm_num

theorem squareD_deriv (he : 0 < ε) (v u : ℝ) :
    HasDerivAt (squareD ε v) (squareDD ε u) u := by
  have hh := (hasDerivAt_id' u).sub_const v
  convert (((hh.const_mul 2).add ((radius_deriv he u).add
    ((hasDerivAt_id' u).mul (ratio_deriv he u)))).sub_const
      (radius ε v + v^2/radius ε v)) using 1
  · rfl
  unfold squareDD
  ring

theorem squareDD_deriv (he : 0 < ε) (u : ℝ) :
    HasDerivAt (squareDD ε) (3*ε^2/radius ε u^5) u := by
  have hp := radius_pos he u
  convert (((ratio_deriv he u).const_mul 2).add
    ((hasDerivAt_id' u).mul (ratio_second he u))).const_add 2 using 1
  · rfl
  field_simp
  rw [radius_sq he]
  ring

end AncientKRF.Soliton.Newton
end
