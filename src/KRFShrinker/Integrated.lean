/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowDensityFlux.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Product

/-! # The mass of an expanding cutoff in the fixed reference metric -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set
open scoped NNReal
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Analysis.Integration.Measure.Chart

local notation "E₀" => EuclideanSpace ℝ (Fin n)
local notation "N₀" => Module.finrank ℝ E₀
local notation "W₀" => Icc (1/2 : ℝ) 2
variable (c : Seed B) (p : M) {σ : ℕ → ℕ} {ℓ : ℝ → (space c).M → ℝ}
private local instance : MeasurableSpace (space c).M := borel (space c).M
private local instance : BorelSpace (space c).M := ⟨rfl⟩


theorem cutoff_mass (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (μ : MeasureTheory.Measure (W₀)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric (𝓡 n) (space c).M)
    (ψ : C(W₀, ℝ))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → NNReal) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun i => ∫ z : W₀ × (space c).M,
      Analysis.Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf (reference c) (space c).basepoint z.2) *
      (ψ z.1 * (Analysis.Integration.Measure.riemannianVolumeDensity R ((limit c).metric (0 - z.1)) z.2 *
        perelmanDensity (N₀) z.1 (ℓ z.1) z.2))
      ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) l
      (𝓝 ((∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal)) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let _ := riemannianVolumeMeasure_sigmaFinite R
  let g : W₀ → SmoothRiemannianMetric (𝓡 n) (space c).M := fun theta => (limit c).metric (0 - theta)
  let ρ : W₀ × (space c).M → ℝ := fun z => Analysis.Integration.Measure.riemannianVolumeDensity R (g z.1) z.2
  let u : W₀ → (space c).M → ℝ := fun theta =>
    perelmanDensity (N₀) theta (ℓ theta)
  have hm : Integrable (fun z => ρ z * u z.1 z.2)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) :=
    integrable_density c p hl hmass μ R
  have hw : Integrable (fun z => ψ z.1 * (ρ z * u z.1 z.2))
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) :=
    hm.bdd_mul (c := ‖ψ‖) (ψ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => ψ.norm_coe_le_norm z.1)
  have hmass (theta : W₀) :
      (∫ x, ρ (theta, x) * u theta x
        ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R) =
        (asymptoticReducedVolume F.S 0 p).toReal := by
    have he := Analysis.Integration.Measure.integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul R (g theta) (u theta)
    change (∫ x, u theta x ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g theta)) =
      (∫ x, ρ (theta, x) * u theta x ∂riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R) at he
    rw [← he]
    have hu : Continuous (u theta) := by
      unfold u perelmanDensity
      exact continuous_const.mul (Real.continuous_exp.comp
        ((density_potential_cont c p hl).comp (continuous_const.prodMk continuous_id)).neg)
    have hu0 (x : (space c).M) : 0 ≤ u theta x :=
      (mul_pos (prefactor_pos _ (ratio_pos theta)) (Real.exp_pos _)).le
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hu.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (density_total c p hmass theta)
  have htotal : (∫ z, ψ z.1 * (ρ z * u z.1 z.2)
      ∂μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) =
      (∫ theta, ψ theta ∂μ) * (asymptoticReducedVolume F.S 0 p).toReal := by
    rw [integral_prod _ hw]
    simp_rw [integral_const_mul, hmass]
    exact integral_mul_const _ _
  have h := Analysis.Integration.Integral.tendsto_integral_evalue_smul
    ((DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (reference c) (space c).basepoint).comp continuous_snd).aemeasurable
    (Eventually.of_forall fun z => riemannianEDistOf_ne_top (reference c) (space c).basepoint z.2)
    hw a ha
  rw [htotal] at h
  exact h

end Backward
end AncientKRF
end
