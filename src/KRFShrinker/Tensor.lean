/-
Adapted from DifferentialGeometry, Perelman/KappaSolutions/BackwardFlowRigidity.lean.
Apache-2.0. See LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry.
Changes for H03: use the closed ancient Kähler flow, pointwise curvature
control and the H03 space-time estimates in place of curvature-operator assumptions.
-/
import KRFShrinker.DensityLip
import DifferentialGeometry.Analysis.Parabolic.WeakEquationManifold

/-! # Global tensor tests from the local weak inequality -/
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

private local instance : MeasurableSpace E₀ := borel E₀
private local instance : BorelSpace E₀ := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

omit [ConnectedSpace M] in
theorem gram_time_cont (α : (space c).M) (i j : Fin N₀) :
    ContinuousOn (fun z : ℝ × (space c).M =>
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
        ((limit c).metric (0-z.1)) α z.2 i j)
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) := by
  have hmap : ContinuousOn (fun z : ℝ × (space c).M => (0 - z.1, z.2))
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) :=
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : MapsTo (fun z : ℝ × (space c).M => (0 - z.1, z.2))
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet)
      (Iio 0 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) :=
    fun z hz => ⟨show 0 - z.1 < 0 from sub_neg.mpr (lt_trans (by norm_num : (0:ℝ) < 1/2) hz.1.1), hz.2⟩
  have hc : ContinuousOn
      ((fun z : ℝ × (space c).M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix ((limit c).metric z.1) α z.2 i j) ∘
        (fun z : ℝ × (space c).M => (0 - z.1, z.2)))
      (Ioo (1/2 : ℝ) 2 ×ˢ (trivializationAt E₀ (TangentSpace (𝓡 n)) α).baseSet) :=
    ((full c).solution.smoothMetric.chartGramMatrix_continuousOn_carrier α i j).comp hmap hmaps
  exact hc

theorem tensor_le (hl : WindowLimit c p σ ℓ) (hcont : ∀ t, Continuous (ℓ t))
    (χ : C((space c).M, ℝ)) (hχc : HasCompactSupport (χ : (space c).M → ℝ)) (hχ0 : ∀ x, 0 ≤ χ x)
    {C : ℝ≥0} (hχ : ∀ x y, edist (χ x) (χ y) ≤ C * riemannianEDistOf (reference c) x y)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo (1/2 : ℝ) 2) (hψ0 : ∀ t, 0 ≤ ψ t) :
    let u := fun t => perelmanDensity (N₀) t (ℓ t)
    let g := fun t => (limit c).metric (0 - t)
    Integrable (fun t => ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) volume ∧
    Integrable (fun t => deriv ψ t * ∫ x, u t x * χ x
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) volume ∧
    (∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t)) ≤
      ∫ t, deriv ψ t * ∫ x, u t x * χ x
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := 𝓡 n) (M := (space c).M) (g t) := by
  let : ConnectedSpace (space c).M := c.targetConn
  let : LocallyCompactSpace (space c).M := ChartedSpace.locallyCompactSpace E₀ _
  let u : ℝ → C((space c).M, ℝ) := fun t =>
    ⟨perelmanDensity N₀ t (ℓ t), continuous_const.mul (Real.continuous_exp.comp (hcont t).neg)⟩
  apply Analysis.Parabolic.integral_tensor_test_le_of_chart_weak_le isOpen_Ioo
    (fun t => (limit c).metric (0 - t)) u
    (density_lip c p hl) (gram_time_cont c)
    (fun α φ hφ hφc hφs hφ0 => limit_weak_le c p hl α hφ hφc hφs hφ0)
    (reference c) χ hχc hχ0 hχ hψ hψc hψs hψ0

end Backward
end AncientKRF
end
