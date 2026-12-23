import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverse scalar barrier on a compact space

At a spatial minimum suppose the time derivative is at least 2 c u².
For a positive function the maximum of u⁻¹ + c(t-a) must lie at
the left endpoint. In particular such evolution cannot last forever.
-/
open Filter Set
open scoped Topology
namespace AncientKRF.Reduction

theorem nonneg_at_right_max {f : ℝ → ℝ} {a b t d : ℝ} (ht : t ∈ Icc a b) (ha : a < t)
    (hm : IsMaxOn f (Icc a b) t) (hd : HasDerivAt f d t) : 0 ≤ d := by
  have hs : segment ℝ t a ⊆ Icc a b := by
    rw [segment_symm,segment_eq_Icc ha.le]
    exact Icc_subset_Icc_right ht.2
  have h := hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hs)
  change (a-t) * d ≤ 0 at h
  exact nonneg_of_mul_nonpos_right h (sub_neg.mpr ha)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {u : ℝ → X → ℝ}
  {a b c B : ℝ}

theorem inverse_bound (hc : 0 < c)
    (hu : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc a b ×ˢ univ))
    (hp : ∀ t ∈ Icc a b, ∀ x, 0 < u t x)
    (hd : ∀ t ∈ Icc a b, a < t → ∀ x, IsLocalMin (u t) x →
      ∃ d, HasDerivAt (fun s => u s x) d t ∧ 2 * c * u t x ^ 2 ≤ d)
    (h0 : ∀ x, (u a x)⁻¹ ≤ B)
    {s : ℝ} (hs : s ∈ Icc a b) (y : X) :
    (u s y)⁻¹ + c * (s-a) ≤ B := by
  let W : ℝ × X → ℝ := fun p => (u p.1 p.2)⁻¹ + c * (p.1 - a)
  have hW : ContinuousOn W (Icc a b ×ˢ univ) :=
    (hu.inv₀ (fun p h => (hp _ h.1 _).ne')).add
      (continuousOn_const.mul (continuous_fst.continuousOn.sub continuousOn_const))
  have hsy : (s,y) ∈ Icc a b ×ˢ (univ : Set X) := ⟨hs,mem_univ _⟩
  obtain ⟨⟨t,x⟩,ht,hm⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨(s,y),hsy⟩ hW
  have ht' : t ∈ Icc a b := ht.1
  by_cases he : a = t
  · subst t
    refine (hm hsy).trans ?_
    simpa [W] using h0 x
  have hat := lt_of_le_of_ne ht'.1 he
  have hx : IsLocalMin (u t) x := by
    apply Eventually.of_forall
    intro z
    have hz : (u t z)⁻¹ + c * (t-a) ≤ (u t x)⁻¹ + c * (t-a) :=
      hm (show (t,z) ∈ Icc a b ×ˢ univ from ⟨ht',mem_univ _⟩)
    exact (inv_le_inv₀ (hp t ht' z) (hp t ht' x)).mp (le_of_add_le_add_right hz)
  obtain ⟨d,hder,hlo⟩ := hd t ht' hat x hx
  have hmax : IsMaxOn (fun r => (u r x)⁻¹ + c * (r-a)) (Icc a b) t :=
    fun r hr => hm (show (r,x) ∈ Icc a b ×ˢ univ from ⟨hr,mem_univ _⟩)
  have hdW : HasDerivAt (fun r => (u r x)⁻¹ + c * (r-a))
      (-d / (u t x)^2 + c) t := by
    simpa only [mul_one] using! (hder.inv (hp t ht' x).ne').add
      (((hasDerivAt_id' t).sub_const a).const_mul c)
  have hnonneg := nonneg_at_right_max ht' hat hmax hdW
  have hdiv : 2 * c ≤ d / (u t x)^2 :=
    (le_div_iff₀ (pow_pos (hp t ht' x) 2)).mpr hlo
  rw [neg_div] at hnonneg
  linarith

theorem no_positive_future [Nonempty X] (hc : 0 < c)
    (hu : Continuous (fun p : ℝ × X => u p.1 p.2))
    (hp : ∀ t, a ≤ t → ∀ x, 0 < u t x)
    (hd : ∀ t, a < t → ∀ x, IsLocalMin (u t) x →
      ∃ d, HasDerivAt (fun s => u s x) d t ∧ 2 * c * u t x ^ 2 ≤ d) : False := by
  have h0 : Continuous (fun x => (u a x)⁻¹) :=
    (hu.comp (continuous_const.prodMk continuous_id)).inv₀
      (fun x => (hp a le_rfl x).ne')
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h0.continuousOn
  let B := (u a y)⁻¹
  have hB : 0 < B := inv_pos.mpr (hp a le_rfl y)
  let t := a + (B + 1) / c
  have ht : a ≤ t := le_add_of_nonneg_right (by positivity)
  have h := inverse_bound (u := u) (a := a) (b := t) (B := B) hc hu.continuousOn
    (fun r hr => hp r hr.1) (fun r _ => hd r) (fun z => hy (mem_univ z))
    (s := t) ⟨ht,le_rfl⟩ y
  have he : c * (t-a) = B + 1 := by
    unfold t
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne']
  linarith [inv_pos.mpr (hp t ht y)]

end AncientKRF.Reduction
