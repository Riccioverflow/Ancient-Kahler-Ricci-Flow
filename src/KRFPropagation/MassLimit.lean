import KRFPropagation.Sandwich
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume

/-! # Exact mass on any pointwise limit of the pulled-back potentials -/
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
set_option maxHeartbeats 1450000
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
variable [ConnectedSpace M]

/-- No equality case of reduced-volume monotonicity is used here. -/
theorem exact_mass (B : Train F J κ) (p : M) (hp : ∀ i, B.p i = p)
    (hK : F.IsTypeI) (hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (D : CanonicalMetricCompactness (B.pointed zero_lt_one).atZero)
    (f : D.compactness.limit.M → ℝ)
    (hf : ∀ x, Tendsto (fun i => redLength F.S 0 p
      (D.compactness.maps.map i x) (B.T (D.compactness.subseq i))) atTop (𝓝 (f x))) :
    normalizedShrinkerMass D.compactness.limit.metric f =
      asymptoticReducedVolume F.S 0 p := by
  let P := D.compactness.limit
  let σ := D.compactness.subseq
  let Φ := D.compactness.maps
  let N := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let A := perelmanDensityPrefactor N 1
  let fs : ℕ → M → ℝ≥0∞ := fun i => weight F 0 p (B.T i)
  have hm (i : ℕ) : Measurable (fs i) := weight_measurable B.sol le_rfl (B.pos i) p
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay hK
  have hc : Tendsto (fun i => ∫⁻ y, fs (σ i) y
      ∂riemannianVolumeMeasure (𝓡 n) M ((B.term (σ i)).metric 0))
      atTop (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
    apply ((volume_limit B.sol le_rfl p).comp
      (B.large.comp D.compactness.strictMono.tendsto_atTop)).congr'
    refine Eventually.of_forall fun i => ?_
    dsimp only [Function.comp_apply]
    rw [anchor_metric]
    exact (weight_total F 0 p (B.pos (σ i))).symm
  have hlim (x : P.M) : Tendsto (fun i => fs (σ i) (Φ.map i x))
      atTop (𝓝 (ENNReal.ofReal (perelmanDensity N 1 f x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := A)).mul (Real.continuous_exp.continuousAt.tendsto.comp (hf x).neg))
  rw [KappaSolutions.normalizedShrinkerMass_eq_lintegral_perelmanDensity_one]
  apply Φ.lintegral_eq_of_tendsto_of_tightness D.compactness.convergence.metrics
    D.domain_eq_canonical D.compactness.limit_complete fs hm
    (fun _ _ => ⟨ENNReal.ofReal A,ENNReal.ofReal_ne_top,Eventually.of_forall
      (fun i x _ => weight_bounded B.sol le_rfl (B.pos (σ i)) p (Φ.map i x))⟩)
    hlim hc
  intro ε hε
  obtain ⟨R,hR⟩ := tight B.sol k hk hdim hε
  refine ⟨R,Eventually.of_forall fun i => ?_⟩
  change (∫⁻ y in (riemannianBallOf ((B.term (σ i)).metric 0) (B.p (σ i)) R)ᶜ,
    weight F 0 p (B.T (σ i)) y
    ∂riemannianVolumeMeasure (𝓡 n) M ((B.term (σ i)).metric 0)) ≤ ε
  rw [hp,anchor_metric]
  exact (hR 0 le_rfl _ (B.pos (σ i)) p).le

end Backward
end AncientKRF
