import FullKRF.PointedCloseness

/-! # Comparison of the first and the last factor using the same period -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {m l : ℕ} {a α e x y u v A V R S t : ℝ}

/-- The error bound on the normalized quantity (R s)^l A. -/
def PeriodBand (e x V A : ℝ) (l : ℕ) : Prop :=
  (1-e)*V ≤ x^l*A ∧ x^l*A ≤ (1+e)*V

theorem band_of_integral (hu : 0 < u)
    (hb : (1-e)*V*(u^l)⁻¹ ≤ R^l*A ∧ R^l*A ≤ (1+e)*V*(u^l)⁻¹) :
    PeriodBand e (R*u) V A l := by
  have hp := pow_pos hu l
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ hp,le_div_iff₀ hp] at hb
  unfold PeriodBand
  rw [mul_pow,show R^l*u^l*A = R^l*A*u^l by ring]
  exact hb

theorem PeriodBand.weaken (h : PeriodBand e x V A l) (he : e ≤ t) (hv : 0 ≤ V) :
    PeriodBand t x V A l :=
  ⟨le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) hv) h.1,
   h.2.trans (mul_le_mul_of_nonneg_right (add_le_add_right he 1) hv)⟩

/-- Direct endpoint comparison. Its constant does not involve the
number of intermediate overlaps. -/
theorem PeriodBand.compare (h : PeriodBand e x V A l) (h' : PeriodBand e y V A l)
    (hx : 0 < x) (hy : 0 < y) (hv : 0 < V) (hl : 0 < l)
    (he : 0 ≤ e) (he' : e < 1/4) : (1-2*e)*x ≤ y := by
  have hη : 0 < 1-2*e := by linarith
  have hc : (1-2*e)^l * (1+e) ≤ 1-e := by
    have hpow := pow_le_of_le_one hη.le (by linarith) hl.ne'
    apply (mul_le_mul_of_nonneg_right hpow (by linarith : 0 ≤ 1+e)).trans
    nlinarith [sq_nonneg e]
  apply le_of_pow_le_pow_left₀ hl.ne' hy.le
  apply le_of_mul_le_mul_right _ (show 0 < (1+e)*V by positivity)
  calc
    _ = x^l * ((1-2*e)^l * (1+e) * V) := by rw [mul_pow]; ring
    _ ≤ x^l * ((1-e)*V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hv.le) (by positivity)
    _ ≤ x^l * (y^l*A) := mul_le_mul_of_nonneg_left h'.1 (by positivity)
    _ = y^l * (x^l*A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2 (by positivity)

/-- The threshold a is chosen to discard at most α/4 of the initial
scalar curvature. -/
structure Margins (m : ℕ) (α a e : ℝ) : Prop where
  positive : 0 < α
  half : α ≤ 1/2
  floor_pos : 0 < a
  loss : 4*m*a ≤ α/4
  nonneg : 0 ≤ e
  error : e < α/8

theorem Margins.multiplier (h : Margins m α a e) : 1/2 < 1-2*e ∧ 1-2*e ≤ 1 := by
  constructor <;> linarith only [h.half,h.nonneg,h.error]

theorem Margins.small (h : Margins m α a e) : e < 1/4 := by
  linarith only [h.error,h.half]

theorem Margins.final (h : Margins m α a e) :
    1-α < (1-2*e)*(1-4*m*a) := by
  nlinarith only [h.error,h.positive,h.loss,mul_nonneg h.nonneg
    (by have := h.floor_pos; positivity : 0 ≤ 4*m*a)]

end Paper
end AncientKRF
end
