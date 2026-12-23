import KRFSphere.DbarEstimate

/-! # Estimate on the inverse with prescribed zero -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {A : ℝ} {u v : ℂ → F}

omit [CompleteSpace F] in
theorem dbar_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (dbar u) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  exact ((hd.clm_apply contDiff_const).add
    ((hd.clm_apply contDiff_const).const_smul Complex.I)).const_smul (1/2:ℝ)

/-- This estimate uses only the data on the two radius-four disks. -/
theorem normal_estimate (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (h : Matches (fun _ => 1) u v) {p : ℂ} (hp : u p = 0) (ha : 0 ≤ A)
    (hf : ∀ z, ‖z‖ ≤ 4 → ‖dbar u z‖ ≤ A) (hg : ∀ z, ‖z‖ ≤ 4 → ‖dbar v z‖ ≤ A) :
    (∀ z, ‖u z‖ ≤ 64*A) ∧ (∀ z, ‖v z‖ ≤ 64*A) := by
  obtain ⟨a,b,ha',hb',he,hd,h₁,h₂⟩ := bounded_pair (dbar_smooth hu) (dbar_smooth hv)
    (h.dbar normal_weight hu) ha hf hg
  let c : ℂ → F := fun _ => -a p
  have hc : ContDiff ℝ ∞ c := contDiff_const
  have hm : Matches (fun _ => 1) c c := fun z _ => (one_smul ℂ (c z)).symm
  have hu' : dbar u = dbar (a+c) := by
    funext z
    have hz : dbar c z = 0 := (complex_iff (hc.differentiable (by decide) z)).mp
      (differentiableAt_const _)
    rw [dbar_add (ha'.differentiable (by decide) z) (hc.differentiable (by decide) z),hd,hz,add_zero]
  have hp' : u p = (a+c) p := by rw [hp,Pi.add_apply,show c p = -a p from rfl,add_neg_cancel]
  obtain ⟨r,s⟩ := normal_unique h (he.add hm) hu hv (ha'.add hc) (hb'.add hc) hu' hp'
  rw [r,s]
  have h3 (z : ℂ) : ‖c z‖ ≤ 32*A := (norm_neg (a p)).trans_le (h₁ p)
  exact ⟨fun z => (norm_add_le (a z) (c z)).trans (by linarith [h₁ z,h3 z]),
    fun z => (norm_add_le (b z) (c z)).trans (by linarith [h₂ z,h3 z])⟩

end AncientKRF.Sphere.Dolbeault
end
