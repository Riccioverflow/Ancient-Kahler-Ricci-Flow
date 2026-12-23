import DifferentialGeometry.Analysis.Complex.CauchyTransform.PointwiseEquation
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # A smooth plane solution for compactly supported data -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : ℂ → F}

def dbar (u : ℂ → F) (z : ℂ) : F :=
  (1 / 2 : ℝ) • (fderiv ℝ u z 1 + Complex.I • fderiv ℝ u z Complex.I)

def solve (f : ℂ → F) : ℂ → F :=
  (fun z : ℂ => ((Real.pi : ℂ) * z)⁻¹) ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] f

omit [CompleteSpace F] in
theorem smooth_solve (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (solve f) := by
  have hk := locallyIntegrable_cauchyKernel 0
  simp only [sub_zero] at hk
  exact hc.contDiff_convolution_right _ hk hf

omit [CompleteSpace F] in
theorem solve_apply (f : ℂ → F) (z : ℂ) :
    solve f z = (Real.pi : ℂ)⁻¹ • ∫ w : ℂ, (z - w)⁻¹ • f w := by
  rw [solve,convolution_eq_swap,← integral_smul]
  change (∫ w : ℂ, ((Real.pi : ℂ) * (z-w))⁻¹ • f w) = _
  simp only [mul_inv, mul_smul]

omit [CompleteSpace F] in
theorem solve_disk {R : ℝ} (hf : Continuous f) (hc : Function.support f ⊆ closedBall 0 R) :
    solve f = ambientCauchyIntegral
      (⟨fun w => f w, hf.comp continuous_subtype_val⟩ : C(closedBall (0:ℂ) R, F)) := by
  funext z
  have h (w : ℂ) (hw : w ∉ closedBall 0 R) : (z - w)⁻¹ • f w = 0 := by
    rw [show f w = 0 from not_ne_iff.mp (mt (@hc w) hw),smul_zero]
  rw [solve_apply,← setIntegral_eq_integral_of_forall_compl_eq_zero h,
    ← integral_subtype_comap measurableSet_closedBall]
  rfl

theorem dbar_solve (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    dbar (solve f) = f := by
  funext z
  obtain ⟨R,hr⟩ := (hc.isCompact.union (isCompact_singleton (x := z))).isBounded.subset_ball 0
  have hs : Function.support f ⊆ closedBall 0 R :=
    ((subset_closure.trans subset_union_left).trans hr).trans ball_subset_closedBall
  have hz : z ∈ ball (0:ℂ) R := hr (Or.inr (mem_singleton z))
  obtain ⟨ε,hε,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz)
  obtain ⟨H,hH⟩ := hf.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_closedBall z ε) (isCompact_closedBall z ε)
  let g : C(closedBall (0:ℂ) R, F) := ⟨fun w => f w, hf.continuous.comp continuous_subtype_val⟩
  have hg : HolderOnWith H 1 g {w : closedBall (0:ℂ) R | (w : ℂ) ∈ closedBall z ε} :=
    holderOnWith_one.mpr fun _ hx _ hy => hH hx hy
  rw [solve_disk hf.continuous hs]
  exact (contDiffAt_and_dbar_ambientCauchyIntegral_of_holderOn g hε hb hg
    zero_lt_one le_rfl).2

end AncientKRF.Sphere.Dolbeault
end
