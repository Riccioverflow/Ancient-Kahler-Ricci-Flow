import FullKRF.FactorProduct
import DifferentialGeometry.Geometry.Metric.Comparison.CurveEnergy

/-! # Energies of the projections of a curve in a real model -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace




open DifferentialGeometry.Geometry.Metric.Comparison MeasureTheory

theorem projected_energy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (g : SmoothRiemannianMetric I X) {γ : ℝ → X} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) :
    (riemannianEDistOf g (γ 0) (γ 1)).toReal ^ 2 ≤ curveEnergy g γ 0 1 ∧
    IntervalIntegrable (fun t => g.inner (γ t)
      (mfderiv 𝓘(ℝ,ℝ) I γ t 1) (mfderiv 𝓘(ℝ,ℝ) I γ t 1)) volume 0 1 := by
  have hc : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc 0 1) := (hγ.of_le (by decide)).contMDiffOn
  have hi := integrableOn_inner_mfderiv_self_of_contMDiffOn g hc
  refine ⟨?_,IntegrableOn.intervalIntegrable (by simpa only [uIcc_of_le zero_le_one] using hi)⟩
  have he := edistOf_le_energy g zero_le_one hc hi
  rw [sub_zero,Real.sqrt_one,one_mul] at he
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at ht
  have hp : 0 ≤ curveEnergy g γ 0 1 := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    by_cases h : mfderiv 𝓘(ℝ,ℝ) I γ t 1 = 0
    · simp [h]
    exact (g.pos _ _ h).le
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg ht 2).trans_eq (Real.sq_sqrt hp)

theorem product_energy {γ : ℝ → A.total m}
    (hγ : ContMDiff 𝓘(ℝ,ℝ) ((𝓡 k).prod (𝓡 m)) ∞ γ) :
    A.d (γ 0).1 (γ 1).1 ^ 2 + dist (γ 0).2 (γ 1).2 ^ 2 ≤
      curveEnergy (A.bar m) γ 0 1 := by
  obtain ⟨h₁,i₁⟩ := projected_energy A.g (contMDiff_fst.comp hγ)
  obtain ⟨h₂,i₂⟩ := projected_energy euclideanMetric (contMDiff_snd.comp hγ)
  rw [riemannianEDistOf_euclideanMetric,edist_dist,ENNReal.toReal_ofReal dist_nonneg] at h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold curveEnergy
  rw [← intervalIntegral.integral_add i₁ i₂]
  apply intervalIntegral.integral_congr
  intro t _
  have e₁ := mfderiv_comp_apply t
    (contMDiff_fst.contMDiffAt.mdifferentiableAt one_ne_zero)
    (hγ.contMDiffAt.mdifferentiableAt (by simp)) 1
  have e₂ := mfderiv_comp_apply t
    (contMDiff_snd.contMDiffAt.mdifferentiableAt one_ne_zero)
    (hγ.contMDiffAt.mdifferentiableAt (by simp)) 1
  dsimp only
  rw [bar,SmoothRiemannianMetric.prod_inner_mfderiv,← e₁,← e₂]
  rfl

end RealFactor

end Paper
end AncientKRF
end
