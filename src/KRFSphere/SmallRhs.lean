import KRFSphere.Coefficient

/-! # From coefficient bounds to the nonlinear iteration -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {g : ℂ → F} {A B : ℂ × Jet F → F} {r : ℝ}

theorem scale_bounds : small ≤ 1/scale ∧ 3*small ≤ 1/scale ∧
    ∀ r : ℝ, 4*small*r = r/2/scale := by
  have hs := scale_pos
  unfold small
  generalize scale = x at *
  refine ⟨?_,?_,fun r => ?_⟩
  · field_simp; norm_num
  · field_simp; norm_num
  ring

theorem Coeff.bound (h : Coeff A) (bu : JetBound f 1) :
    DiskBound (rhs A f) (1/scale) := by
  obtain ⟨ht,hs,_⟩ := scale_bounds
  refine ⟨fun z hz => (h.size _ (bu.mem hz)).trans ht,fun x y hx hy => ?_⟩
  change ‖A (input f y) - A (input f x)‖ ≤ _
  apply (h.lip (bu.mem hy) (bu.mem hx)).trans
  apply (mul_le_mul_of_nonneg_left (bu.osc hx hy) small_pos.le).trans
  linarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg ‖y-x‖)]

theorem small_mul (r : ℝ) (hr : 0 ≤ r) : small * r ≤ r/2/scale := by
  have hn := small_pos
  rw [← scale_bounds.2.2 r]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn.le (by norm_num)) hr

theorem small_mixed (r t : ℝ) :
    small * (3*t) * r + small * (r*t) = r/2/scale * t := by
  rw [← scale_bounds.2.2 r]
  generalize small = a
  ring

theorem Coeff.diff (h : Coeff A) (hu : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ g)
    (bu : JetBound f 1) (bv : JetBound g 1) (hr : 0 ≤ r) (hd : JetBound (f-g) r) :
    DiskBound (rhs A f - rhs A g) (r/2/scale) := by
  constructor
  · intro z hz
    change ‖A (input f z) - A (input g z)‖ ≤ r/2/scale
    exact (h.lip (bu.mem hz) (bv.mem hz)).trans
      ((mul_le_mul_of_nonneg_left (jet_distance hu hv hd z) small_pos.le).trans (small_mul r hr))
  intro x y hx hy
  change ‖(A (input f y) - A (input g y)) - (A (input f x) - A (input g x))‖ ≤ _
  exact (four_point (A := A) (K := small) (M := 3*Real.sqrt ‖y-x‖) (d := r*Real.sqrt ‖y-x‖)
    (r := r) (x := input g x) (y := input g y) (u := input f x) (v := input f y)
    convex_box (fun z hz => (h.onBox z hz).differentiableAt (by decide)) h.first small_pos.le h.lip'
    (bv.mem hx) (bv.mem hy) (bu.mem hx) (bu.mem hy)
    (bv.osc hx hy) (bu.osc hx hy) (jet_distance hu hv hd y) (jet_difference hu hv hd x y)).trans_eq
      (small_mixed r _)

theorem Coeff.small_rhs (h : Coeff A) : SmallRhs A := by
  refine ⟨?_,fun _ _ bu => h.bound bu,fun _ _ hu hv bu bv _ hr hd =>
    h.diff hu hv bu bv hr hd⟩
  intro u hu bu
  rw [contDiff_iff_contDiffAt]
  intro z
  exact (h.smooth z _ (bu.1 z)).comp z
    (contDiffAt_id.prodMk (jet_smooth hu).contDiffAt)

theorem compatible_of_coeff (ha : Coeff A) (hb : Coeff B)
    (he : ∀ X : Graph F, Matches normalForm (rhs A X.u) (rhs B X.v)) : Compatible A B :=
  ⟨ha.small_rhs,hb.small_rhs,he⟩

end AncientKRF.Sphere.Dolbeault
end
