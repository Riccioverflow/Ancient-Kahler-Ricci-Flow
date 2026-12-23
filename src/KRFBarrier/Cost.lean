import KRFBarrier.Defect

/-! # Uniform constants for the perturbation on a buffered time slab. -/
noncomputable section
namespace AncientKRF.Harnack

variable {δ ψ x C b : ℝ}

/-- The unshifted lower bound at a unit contact forces a bound on the
time weight independent of the spatial point and of the small parameter. -/
theorem psi_le (hc : 0 ≤ C) (hx : 0 ≤ x) (hd : ψ ≤ δ)
    (h : δ + ψ*x ≤ C * (1 + Real.sqrt x)) : ψ ≤ 2*C := by
  have r := Real.sq_sqrt hx
  have p : 1 + Real.sqrt x ≤ 2 * (1+x) := by
    nlinarith only [hx, r, sq_nonneg (Real.sqrt x - 1)]
  apply le_of_mul_le_mul_right _ (show 0 < 1+x by linarith)
  linarith only [h,hd,mul_le_mul_of_nonneg_left p hc]

theorem cost_le (n : ℕ) (hc : 0 ≤ C) (hx : 0 ≤ x)
    (hp : 0 ≤ ψ) (hd : ψ * (1 + b^2) ≤ δ) (hpC : ψ ≤ 2*C)
    {A B : ℝ} (ha : A ≤ n * C * (1+b+x)) (hb : B ≤ n * C) :
    cost n (3*ψ) (δ+3*ψ*x) A B ≤ 27 * n * C * (δ + ψ*x) := by
  have h1 : ψ ≤ δ := by nlinarith only [hd,mul_nonneg hp (sq_nonneg b)]
  have h2 : ψ*b ≤ δ := by
    have k : b ≤ 1 + b^2 := by nlinarith [sq_nonneg (b-1)]
    exact (mul_le_mul_of_nonneg_left k hp).trans hd
  have h3 : 0 ≤ δ + 3*ψ*x := by have := hp.trans h1; positivity
  have hn : 0 ≤ (n:ℝ)*C := by positivity
  have ha' := mul_le_mul_of_nonneg_left ha (show 0 ≤ 3*ψ by positivity)
  have hb' := mul_le_mul_of_nonneg_left hb h3
  have hc' := mul_le_mul_of_nonneg_right hpC
    (show 0 ≤ (n:ℝ)*3*(δ+3*ψ*x) by positivity)
  unfold cost
  linarith only [ha',hb',hc',mul_le_mul_of_nonneg_left h1 hn,
    mul_le_mul_of_nonneg_left h2 hn,mul_nonneg hn (mul_nonneg hp hx),
    mul_nonneg hn (hp.trans h1)]

/-- Scalar inequality needed to exclude a first contact. Here b = 1/τ,
x = |V|², H is the squared norm of Ric♯ + Id/(2τ). -/
theorem strict_heat (n : ℕ) (hc : 0 ≤ C) (hx : 0 ≤ x)
    (hp : 0 < ψ) (hd : ψ * (1 + b^2) ≤ δ) (hpC : ψ ≤ 2*C)
    {A B R H L dδ dψ : ℝ}
    (ha : A ≤ n * C * (1+b+x)) (hb : B ≤ n * C)
    (hr : 0 ≤ R + cost n (3*ψ) (δ+3*ψ*x) A B)
    (hh : H ≤ C * (1 + b^2))
    (hl : 27*n*C + 2*C < L)
    (hdδ : L*δ ≤ dδ + 2*b*δ)
    (hdψ : L*ψ ≤ dψ) :
    0 < R + dδ + 2*b*δ + dψ*x - 2*ψ*H := by
  have a := cost_le n hc hx hp.le hd hpC ha hb
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hd
  have k := mul_lt_mul_of_pos_right hl (show 0 < δ+ψ*x by positivity)
  linarith only [hr,a,k,hdδ,mul_le_mul_of_nonneg_right hdψ hx,
    mul_le_mul_of_nonneg_left hh hp.le,mul_le_mul_of_nonneg_left hd hc,
    mul_nonneg hc (mul_nonneg hp.le hx)]

end AncientKRF.Harnack
