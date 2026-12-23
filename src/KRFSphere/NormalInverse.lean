import KRFSphere.DbarDisk

/-! # A uniform first-jet bound for the inverse on the normal bundle -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {g : ℂ → F} {K : ℝ}

/-- Value and real differential of a chart representative. -/
abbrev Jet (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :=
  F × (ℂ →L[ℝ] F)

def jet (f : ℂ → F) (z : ℂ) : Jet F := (f z,fderiv ℝ f z)

def JetBound (f : ℂ → F) (K : ℝ) : Prop :=
  (∀ z, ‖jet f z‖ ≤ K) ∧ Half (jet f) K

theorem jet_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (jet f) :=
  hf.prodMk (hf.fderiv_right (by simp))

theorem jet_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    jet (f-g) = jet f - jet g := by
  funext z
  unfold jet
  rw [fderiv_sub (hf.differentiable (by decide) z) (hg.differentiable (by decide) z)]
  rfl

theorem jet_of_estimates (hf : ContDiff ℝ ∞ f) (hk : 0 ≤ K)
    (h₀ : ∀ z, ‖f z‖ ≤ K) (h₁ : ∀ z, ‖fderiv ℝ f z‖ ≤ K)
    (h₂ : Half (fderiv ℝ f) K) : JetBound f (2*K) := by
  constructor
  · intro z
    rw [jet,Prod.norm_def]
    exact (max_le (h₀ z) (h₁ z)).trans (by linarith)
  intro x y
  rw [Prod.norm_def]
  apply max_le
  · change ‖f y - f x‖ ≤ _
    rcases le_total ‖y-x‖ 1 with hd|hd
    · have hh := (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hf.differentiable (by decide) z) (fun z _ => h₁ z)
        (mem_univ x) (mem_univ y)
      exact hh.trans (mul_le_mul (by linarith) (Real.le_sqrt_of_sq_le
        (by nlinarith [norm_nonneg (y-x)])) (norm_nonneg _) (by positivity))
    apply (norm_sub_le _ _).trans
    exact (show ‖f y‖ + ‖f x‖ ≤ 2*K by linarith [h₀ x,h₀ y]).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hd))
  exact (h₂ x y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- The numerical value is only an upper bound. -/
def scale : ℝ := 1099511631936

theorem scale_pos : 0 < scale := by unfold scale; norm_num

variable [CompleteSpace F]

theorem inverse_bound (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Matches (fun _ => 1) f g) (hp : f 0 = 0) (hk : 0 ≤ K)
    (ha : DiskBound (dbar f) K) (hb : DiskBound (dbar g) K) :
    JetBound f (scale*K) ∧ JetBound g (scale*K) := by
  have hd : Matches normalForm (dbar f) (dbar g) := h.dbar normal_weight hf
  have he := hd.flip (fun _ hz => normal_weight.form_inverse hz)
  have h₁ := ha.extend hb hd hk
  have h₂ := hb.extend ha he hk
  obtain ⟨a,b,c,d,e,r⟩ := normal_schauder hf hg h hp (show 0 ≤ 16*K by positivity)
    (fun z hz => (ha.1 z hz).trans (by linarith))
    (fun z hz => (hb.1 z hz).trans (by linarith)) h₁ h₂
  let L := 34359738498 * (16*K)
  rw [show scale*K = 2*L by unfold scale L; ring]
  have hle : 64*(16*K) ≤ L := by unfold L; linarith
  have hl : 34359738370*(16*K) ≤ L := by unfold L; linarith
  exact ⟨jet_of_estimates hf (by unfold L; positivity) (fun z => (a z).trans hle) c
    (fun x y => (e x y).trans (mul_le_mul_of_nonneg_right hl (by positivity))),
    jet_of_estimates hg (by unfold L; positivity) (fun z => (b z).trans hle) d
    (fun x y => (r x y).trans (mul_le_mul_of_nonneg_right hl (by positivity)))⟩

end AncientKRF.Sphere.Dolbeault
end
