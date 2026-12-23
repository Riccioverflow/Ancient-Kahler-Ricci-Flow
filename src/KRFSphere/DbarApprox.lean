import KRFSphere.DbarUniform

/-! # Holomorphic approximation on a disk with controlled error -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

variable {x y : ℂ} {R M : ℝ}

omit [CompleteSpace F] in
theorem dbar_sub {g : ℂ → F} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (f - g) z = dbar f z - dbar g z := by
  rw [dbar,dbar,dbar,fderiv_sub hf hg,sub_apply,sub_apply,smul_sub,sub_add_sub_comm,smul_sub]

theorem analytic_approx (hr : 0 < R) (hf : ContDiff ℝ ∞ f) (hm : 0 ≤ M)
    (hb : ∀ z ∈ closedBall x R, ‖dbar f z‖ ≤ M) :
    ∃ h : ℂ → F, (∀ z ∈ ball x R, DifferentiableAt ℂ h z) ∧
      ∀ z ∈ ball x R, ‖f z - h z‖ ≤ 4 * R * M := by
  have hs := dbar_smooth hf
  let g : C(closedBall x R, F) :=
    ⟨fun z => dbar f z,hs.continuous.comp continuous_subtype_val⟩
  have hn : ‖g‖ ≤ M := (ContinuousMap.norm_le _ hm).mpr fun w => hb w w.property
  obtain ⟨H,hH⟩ := hs.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall x R) (isCompact_closedBall x R)
  let v := ambientCauchyIntegral g
  refine ⟨f-v,?_,?_⟩
  · intro z hz
    obtain ⟨ε,hε,hb'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz)
    have hg : HolderOnWith H 1 g {w : closedBall x R | (w : ℂ) ∈ closedBall z ε} :=
      holderOnWith_one.mpr fun w _ b _ => hH w.property b.property
    obtain ⟨hd,he⟩ := contDiffAt_and_dbar_ambientCauchyIntegral_of_holderOn
      g hε hb' hg zero_lt_one le_rfl
    have hu := hf.differentiable (by decide) z
    have hv : DifferentiableAt ℝ v z := hd.differentiableAt (by decide)
    rw [complex_iff (hu.sub hv),dbar_sub hu hv,show dbar v z = dbar f z from he,sub_self]
  intro z hz
  rw [Pi.sub_apply,sub_sub_cancel]
  apply ((cauchyLinearMap x R hr g).norm_coe_le_norm
    ⟨z,ball_subset_closedBall hz⟩).trans
  exact (norm_cauchyLinearMap_le x R hr g).trans (mul_le_mul_of_nonneg_left hn (by positivity))

end AncientKRF.Sphere.Dolbeault
end
