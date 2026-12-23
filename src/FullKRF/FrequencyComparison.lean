import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! # A quantitative backward energy inequality for perturbations of a heat equation -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Frequency
set_option maxHeartbeats 650000

variable {a b C : ℝ} {H D : ℝ → ℝ}


theorem exp_bound {y : ℝ → ℝ} {c : ℝ} (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ v, HasDerivAt y v x ∧ v ≤ c * y x) :
    y b ≤ y a * Real.exp (c * (b-a)) := by
  let f := fun t => y t * Real.exp (c * (b-t))
  have hf : ContinuousOn f (Icc a b) := hy.mul (by fun_prop)
  have hh (x : ℝ) (hx : x ∈ interior (Icc a b)) :
      ∃ r, HasDerivAt f r x ∧ r ≤ 0 := by
    rw [interior_Icc] at hx
    obtain ⟨v,hv,h⟩ := hd x hx
    refine ⟨_,hv.mul (((hasDerivAt_id' x).const_sub b).const_mul c).exp,?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (Real.exp_pos (c * (b-x))).le]
  have hm : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hf
    · intro x hx
      obtain ⟨_,h,_⟩ := hh x hx
      exact h.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨_,h,h'⟩ := hh x hx
    rwa [h.deriv]
  simpa [f] using hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- H includes the small positive error for the outer cutoff.
D is the Dirichlet integral with the same weight. -/
structure Estimates (a b C : ℝ) (H D : ℝ → ℝ) : Prop where
  constant : 0 ≤ C
  mass : ContinuousOn H (Icc a b)
  energy : ContinuousOn D (Icc a b)
  positive : ∀ t ∈ Icc a b, 0 < H t
  nonneg : ∀ t ∈ Icc a b, 0 ≤ D t
  evolution : ∀ t ∈ Ioo a b, ∃ h d, HasDerivAt H h t ∧ HasDerivAt D d t ∧
    -(C * (H t + D t)) ≤ h ∧
    ∀ p : ℝ, 0 ≤ p → d - p*h + 2*p*(D t - p*H t) ≤ C*(D t + (1+p)*H t)

theorem Estimates.frequency (h : Estimates a b C H D) {t : ℝ} (ht : t ∈ Icc a b) :
    1 + D t / H t ≤ (1 + D a / H a) * Real.exp (2*C * (t-a)) := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  apply exp_bound (y := fun x => 1 + D x / H x) ht.1
  · exact continuousOn_const.add ((h.energy.mono hs).div (h.mass.mono hs)
      fun x hx => (h.positive x (hs hx)).ne')
  intro x hx
  obtain ⟨v,w,hv,hw,_,he⟩ := h.evolution x ⟨hx.1,hx.2.trans_le ht.2⟩
  have hH := h.positive x (hs (Ioo_subset_Icc_self hx))
  have hD := h.nonneg x (hs (Ioo_subset_Icc_self hx))
  refine ⟨_,(hw.div hv hH.ne').const_add 1,?_⟩
  have hj := he (D x / H x) (div_nonneg hD hH.le)
  rw [div_mul_cancel₀ _ hH.ne',sub_self,mul_zero,add_zero,add_mul,one_mul,
    div_mul_cancel₀ _ hH.ne'] at hj
  have hl : w - D x / H x * v ≤ 2*C*(H x + D x) := by
    nlinarith only [hj,mul_nonneg h.constant hH.le]
  rw [show (w * H x - D x * v) / H x ^ 2 = (w - D x / H x * v) / H x by
    field_simp]
  apply (div_le_div_of_nonneg_right hl hH.le).trans_eq
  field_simp


/-- A single constant controls the growth of the energy quotient all the way
to the endpoint, independent of the size of the regularization there. -/
theorem Estimates.lower (h : Estimates a b C H D) (hab : a ≤ b)
    {A B : ℝ} (hA : 0 < A) (h₀ : A ≤ H a) (h₁ : D a ≤ B) :
    A / Real.exp (C * ((1 + B/A) * Real.exp (2*C*(b-a))) * (b-a)) ≤ H b := by
  let K := (1 + B/A) * Real.exp (2*C*(b-a))
  have ha := h.nonneg a (left_mem_Icc.mpr hab)
  have hc := h.constant
  have hq (x : ℝ) (hx : x ∈ Ioo a b) : H x + D x ≤ K * H x := by
    have hx' := Ioo_subset_Icc_self hx
    have hp := h.positive x hx'
    have hr : 1 + D x / H x ≤ K := by
      refine (h.frequency hx').trans ?_
      apply mul_le_mul (add_le_add le_rfl ((div_le_div_of_nonneg_right h₁ (hA.le.trans h₀)).trans
        (div_le_div_of_nonneg_left (ha.trans h₁) hA h₀)))
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity))
      · positivity
      have := ha.trans h₁
      positivity
    simpa only [add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] using
      mul_le_mul_of_nonneg_right hr hp.le
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      ∃ v, HasDerivAt (fun t => -H t) v x ∧ v ≤ -(C*K) * -H x := by
    obtain ⟨v,_,hv,_,hl,_⟩ := h.evolution x hx
    refine ⟨_,hv.neg,?_⟩
    nlinarith only [hl,mul_le_mul_of_nonneg_left (hq x hx) hc]
  have he := exp_bound hab h.mass.neg hd
  rw [Pi.neg_apply,Pi.neg_apply,neg_mul (C*K),Real.exp_neg,← div_eq_mul_inv,neg_div] at he
  exact (div_le_div_of_nonneg_right h₀ (Real.exp_pos _).le).trans (neg_le_neg_iff.mp he)

/-- No family of cutoff energies with a positive lower bound at the
initial time can have arbitrarily small terminal mass. -/
theorem obstruction (hab : a ≤ b) {A B : ℝ} (hA : 0 < A)
    (h : ∀ ε : ℝ, 0 < ε → ∃ H D, Estimates a b C H D ∧
      A ≤ H a ∧ D a ≤ B ∧ H b < ε) : False := by
  obtain ⟨_,_,hh,h₀,h₁,he⟩ := h
    (A / Real.exp (C * ((1 + B/A) * Real.exp (2*C*(b-a))) * (b-a))) (by positivity)
  exact he.not_ge (hh.lower hab hA h₀ h₁)

end Frequency

end Paper
end AncientKRF
end
