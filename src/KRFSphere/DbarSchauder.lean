import KRFSphere.DbarImprove
import KRFSphere.DbarFinite

/-! # A global Schauder estimate for the normal equation -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {g : ℂ → F} {K : ℝ}

theorem schauder_half (hf : ContDiff ℝ ∞ f) (hfin : ∃ H ≥ (0:ℝ), Half (fderiv ℝ f) H)
    (hK : 0 ≤ K) (hk : Half (dbar f) K) : Half (fderiv ℝ f) (34359738370*K) := by
  let S := {H : ℝ | 0 ≤ H ∧ Half (fderiv ℝ f) H}
  have hs : S.Nonempty := hfin
  have h₀ : ∀ H ∈ S, 0 ≤ H := fun _ h => h.1
  have hb : BddBelow S := ⟨0,h₀⟩
  have hH : 0 ≤ sInf S := le_csInf hs h₀
  have hh : Half (fderiv ℝ f) (sInf S) := by
    intro x y
    by_cases hy : y = x
    · simp [hy]
    have h := Real.sqrt_pos.mpr (norm_sub_pos_iff.mpr hy)
    exact (div_le_iff₀ h).mp (le_csInf hs fun _ hu => (div_le_iff₀ h).mpr (hu.2 x y))
  have hl : sInf S ≤ sInf S / 2 + 17179869185*K :=
    csInf_le hb ⟨by positivity,half_improve hf hH hh hK hk⟩
  exact fun x y => (hh x y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

omit [CompleteSpace F] in
theorem derivative_sup {H A : ℝ} (hf : ContDiff ℝ ∞ f) (ha : ∀ z, ‖f z‖ ≤ A)
    (hH : 0 ≤ H) (hh : Half (fderiv ℝ f) H) (x : ℂ) :
    ‖fderiv ℝ f x‖ ≤ 2*A + H := by
  have h := (norm_nonneg _).trans (ha x)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have h₁ := remainder_estimate hf hH hh x (x+v)
  rw [remainderAt,add_sub_cancel_left,hv,Real.sqrt_one,mul_one,mul_one,
    ← sub_sub,norm_sub_rev] at h₁
  linarith only [h₁,norm_sub_norm_le (fderiv ℝ f x v) (f (x+v)-f x),
    norm_sub_le (f (x+v)) (f x),ha x,ha (x+v)]

/-- The constants are independent of the dimension of the complex target. -/
theorem normal_schauder (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (fun _ => 1) f g) {p : ℂ} (hp : f p = 0)
    (hK : 0 ≤ K) (h₁ : ∀ z, ‖z‖ ≤ 4 → ‖dbar f z‖ ≤ K)
    (h₂ : ∀ z, ‖z‖ ≤ 4 → ‖dbar g z‖ ≤ K)
    (h₃ : Half (dbar f) K) (h₄ : Half (dbar g) K) :
    (∀ z, ‖f z‖ ≤ 64*K) ∧ (∀ z, ‖g z‖ ≤ 64*K) ∧
    (∀ z, ‖fderiv ℝ f z‖ ≤ 34359738498*K) ∧
    (∀ z, ‖fderiv ℝ g z‖ ≤ 34359738498*K) ∧
    Half (fderiv ℝ f) (34359738370*K) ∧ Half (fderiv ℝ g) (34359738370*K) := by
  obtain ⟨a,b⟩ := normal_estimate hf hg h hp hK h₁ h₂
  have hu := schauder_half hf (derivative_half_finite hf hg h) hK h₃
  have hv := schauder_half hg (derivative_half_finite hg hf (h.flip normal_weight.inverse)) hK h₄
  refine ⟨a,b,fun z => ?_,fun z => ?_,hu,hv⟩
  · linarith only [derivative_sup hf a (by positivity) hu z]
  · linarith only [derivative_sup hg b (by positivity) hv z]

end AncientKRF.Sphere.Dolbeault
end
