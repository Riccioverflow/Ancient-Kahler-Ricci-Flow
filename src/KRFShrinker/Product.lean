/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowDensityFlux.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.Gradient
import KRFShrinker.Reference
import DifferentialGeometry.Analysis.Integration.Integral.CutoffProfile
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensityIntegrability

/-! # Integrable mass in a fixed volume form on the closed time interval -/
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
set_option maxHeartbeats 660000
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
local instance : MeasurableSpace (space c).M := borel (space c).M
local instance : BorelSpace (space c).M := ⟨rfl⟩


theorem ratio_pos (r : W₀) : (0:ℝ) < r :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) r.property.1

omit [ConnectedSpace M] in
theorem density_potential_cont (hl : WindowLimit c p σ ℓ) :
    Continuous (fun z : W₀ × (space c).M => ℓ z.1 z.2) := by
  have hh := hl.2.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd) (fun z => ⟨z.1.property,mem_univ z.2⟩)
  exact hh

omit [ConnectedSpace M] in
theorem density_total (hmass : WindowMass c p ℓ) (r : W₀) :
    (∫⁻ x, ENNReal.ofReal (perelmanDensity N₀ r (ℓ r) x)
      ∂riemannianVolumeMeasure (𝓡 n) (space c).M ((limit c).metric (0-r))) =
        asymptoticReducedVolume F.S 0 p := by
  rw [zero_sub,finrank_euclideanSpace_fin]
  exact density_integral c p hmass r.property

theorem integrable_density (hl : WindowLimit c p σ ℓ) (hmass : WindowMass c p ℓ)
    (μ : MeasureTheory.Measure (W₀)) [IsFiniteMeasure μ]
    (R : SmoothRiemannianMetric (𝓡 n) (space c).M) :
    Integrable (fun z : W₀ × (space c).M =>
      Analysis.Integration.Measure.riemannianVolumeDensity R ((limit c).metric (0 - z.1)) z.2 *
        perelmanDensity (N₀) z.1 (ℓ z.1) z.2)
      (μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R)) := by
  have hρ := Analysis.Integration.Measure.riemannianVolumeDensity_family_continuousOn R (limit c).metric
    (full c).solution.smoothMetric.chartGramMatrix_continuousOn_carrier
  have hp : Continuous (fun z : W₀ × (space c).M => (0 - (z.1 : ℝ),z.2)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd
  have hρc := hρ.comp_continuous hp
    (fun z => ⟨show 0 - (z.1 : ℝ) < 0 from sub_neg.mpr (ratio_pos z.1), mem_univ _⟩)
  have hu : Continuous (fun z : W₀ × (space c).M =>
      perelmanDensity (N₀) z.1 (ℓ z.1) z.2) := by
    unfold perelmanDensity perelmanDensityPrefactor
    apply Continuous.mul
    · apply Continuous.rpow_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      intro z
      exact Or.inl (mul_ne_zero (mul_ne_zero (show (4:ℝ) ≠ 0 by norm_num) Real.pi_ne_zero)
        (ne_of_gt (ratio_pos z.1)))
    · exact Real.continuous_exp.comp (density_potential_cont c p hl).neg
  have hw := (hρc.mul hu).aestronglyMeasurable
    (μ := μ.prod (riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) R))
  apply Analysis.Integration.Measure.integrable_prod_volumeDensity_smul_of_lintegral_norm_le μ R
    (fun theta => (limit c).metric (0 - theta))
    (fun z => perelmanDensity (N₀) z.1 (ℓ z.1) z.2) hw
    (C := 1) ENNReal.one_ne_top
  filter_upwards [] with theta
  have htheta : 0 < (theta : ℝ) := ratio_pos theta
  have hnonneg (x : (space c).M) : 0 ≤ perelmanDensity (N₀) theta
      (ℓ theta) x := by
    exact (mul_pos (prefactor_pos _ htheta) (Real.exp_pos _)).le
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  exact (density_total c p hmass theta).le.trans
    ((asymptoticReducedVolume_le_redVolume F.S 0 p one_pos).trans
      (volume_le_one B.sol le_rfl p one_pos))

end Backward
end AncientKRF
end
