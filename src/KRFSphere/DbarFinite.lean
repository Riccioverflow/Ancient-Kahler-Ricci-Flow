import KRFSphere.DbarTaylor

/-! # Finiteness of the derivative Hölder seminorm in a sphere chart -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {x y s : ℂ} {R M : ℝ}

variable {g : ℂ → F}

theorem derivative_extension (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (fun _ => 1) f g) :
    ∃ w : ℂ → ℂ →L[ℝ] F, ContDiff ℝ ∞ w ∧
      Matches (fun _ => 1) (fderiv ℝ f) w := by
  let L (z : ℂ) : ℂ →L[ℝ] ℂ := tangent z • ContinuousLinearMap.id ℝ ℂ
  have ht : ContDiff ℝ ∞ tangent := (tangent_weight.hol.contDiff (n := ∞)).restrict_scalars ℝ
  have hL : ContDiff ℝ ∞ L := ht.smul contDiff_const
  have hd : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  refine ⟨fun z => (fderiv ℝ g z).comp (L z),hd.clm_comp hL,?_⟩
  intro z hz
  have he : g =ᶠ[𝓝 z] f ∘ invChart := by
    filter_upwards [eventually_ne_nhds hz] with y hy
    rw [h y hy,one_smul,Function.comp_apply]
  have hi := (invChart_hasDeriv hz).complexToReal_fderiv
  dsimp only
  rw [he.fderiv_eq, fderiv_comp z (hf.differentiable (by decide) _) hi.differentiableAt,
    hi.fderiv,one_smul]
  ext v
  change fderiv ℝ f (invChart z) (-(4/z^2) * (tangent z * v)) = _
  have hv := tangent_chart hz
  rw [(invChart_hasDeriv hz).deriv] at hv
  rw [← mul_assoc,hv,one_mul]

theorem half_of_sphere (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (fun _ => 1) f g) : ∃ H ≥ (0:ℝ), Half f H := by
  obtain ⟨w,hw,hm⟩ := derivative_extension hf hg h
  obtain ⟨A,hA⟩ := (bounded_normal h hf.continuous hg.continuous).exists_norm_le
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨B,hB⟩ := (bounded_normal hm hs.continuous hw.continuous).exists_norm_le
  have ha := (norm_nonneg _).trans (hA _ (mem_range_self 0))
  have hb := (norm_nonneg _).trans (hB _ (mem_range_self 0))
  refine ⟨max (2*A) B,by positivity,fun a b => ?_⟩
  rcases le_total ‖b-a‖ 1 with hl|hl
  · have hh := (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by decide) z) (fun z _ => hB _ (mem_range_self z))
      (mem_univ a) (mem_univ b)
    exact hh.trans (mul_le_mul (le_max_right _ _) (Real.le_sqrt_of_sq_le
      (by nlinarith [norm_nonneg (b-a)])) (norm_nonneg _) (by positivity))
  apply (norm_sub_le _ _).trans
  have hx : ‖f b‖ + ‖f a‖ ≤ 2*A := by
    linarith [hA _ (mem_range_self b),hA _ (mem_range_self a)]
  exact hx.trans ((le_max_left _ _).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hl)))

theorem derivative_half_finite (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (fun _ => 1) f g) : ∃ H ≥ (0:ℝ), Half (fderiv ℝ f) H := by
  obtain ⟨w,hw,hm⟩ := derivative_extension hf hg h
  exact half_of_sphere (hf.fderiv_right (by simp)) hw hm

end AncientKRF.Sphere.Dolbeault
end
