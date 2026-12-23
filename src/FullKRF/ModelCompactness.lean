import FullKRF.PointedModel
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! # Pointed smooth compactness of the normalized model space -/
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
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


variable {m : ℕ}

namespace PointedModel

/-- Smooth pointed convergence of both tensors using the same partial
diffeomorphisms. The pullbacks need only agree with their extensions on
an open neighborhood of each fixed compact set, eventually. -/
structure Convergence (Q : ℕ → PointedModel.{u} n m κ) (P : PointedModel.{u} n m κ)
    (σ : ℕ → ℕ) where
  chart : ∀ i, PartialDiffeomorph (𝓡 n) (𝓡 n) P.X (Q (σ i)).X ∞
  base : ∀ i, P.p ∈ (chart i).source
  center : ∀ i, chart i P.p = (Q (σ i)).p
  targets : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
    riemannianClosedBallOf (Q (σ i)).H (Q (σ i)).p R ⊆ (chart i).target
  G : ℕ → SmoothRiemannianMetric (𝓡 n) P.X
  L : ℕ → TangentJ (𝓡 n) P.X
  metric : MetricCInfConvergenceOnCompacts G P.H P.H
  complex : Parallel.SmoothCharts L P.J
  pull : ∀ K : Set P.X, IsCompact K → ∀ᶠ i in atTop,
    ∃ U : Set P.X, IsOpen U ∧ K ⊆ U ∧ U ⊆ (chart i).source ∧
      ∀ x ∈ U, let D := mfderiv (𝓡 n) (𝓡 n) (chart i) x;
        (∀ v w, (G i).inner x v w = (Q (σ i)).H.inner (chart i x) (D v) (D w)) ∧
        (∀ v, D (L i x v) = (Q (σ i)).J (chart i x) (D v))

end PointedModel

/-- Pointed smooth compactness in Lemma 3.5, including convergence of J.
The factorwise statement in product coordinates is separate. -/
theorem lemma_3_5_pointed (Q : ℕ → PointedModel.{u} n m κ) :
    ∃ (σ : ℕ → ℕ) (P : PointedModel.{u} n m κ), StrictMono σ ∧
      Nonempty (PointedModel.Convergence Q P σ) := by
  let : NeZero n := (Q 0).nonzero
  obtain ⟨c⟩ := (PointedModel.sequence Q).extract
  obtain ⟨ψ,hψ,hJ⟩ := c.structures
  obtain ⟨G,hG,hg⟩ := c.local_pullbacks (le_refl 0)
  refine ⟨c.index ∘ ψ,PointedModel.limit Q c,c.increasing.comp hψ,
    ⟨⟨fun i => c.chart (ψ i),fun i => c.maps.base_mem (c.ψ (ψ i)),fun i => c.center (ψ i),?_,
      G ∘ ψ,c.pulledJ ∘ ψ,hG.comp_subseq hψ,hJ,?_⟩⟩⟩
  · intro R hR
    filter_upwards [(c.strict.comp hψ).tendsto_atTop.eventually (c.targets R hR)] with i hi
    change riemannianClosedBallOf (Q (c.index (ψ i))).H _ R ⊆ _
    rw [← PointedModel.initial Q]
    exact hi
  · intro K hK
    filter_upwards [hψ.tendsto_atTop.eventually (hg K hK)] with i hi
    obtain ⟨_,U,ho,hK',hs,_,hm,hj⟩ := hi
    refine ⟨U,ho,hK',hs,?_⟩
    intro x hx
    refine ⟨?_,hj x hx⟩
    intro v w
    have ht := hm x hx v w
    rw [PointedModel.initial Q] at ht
    exact ht

end Paper
end AncientKRF
end
