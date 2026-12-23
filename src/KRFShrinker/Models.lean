import KRFSpacetime.Comparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions

/-! # A common family of metric extensions for all backward times -/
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

open Set

open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields

def changeOfSpace (c : Seed B) (i : ℕ) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
  (maps c).partialDiffeomorph (diag c i)

def PullsBack (c : Seed B) (i : ℕ) (G : ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M)
    (U : TopologicalSpace.Opens (space c).M) : Prop :=
  (U : Set (space c).M) ⊆ (changeOfSpace c i).source ∧
  ∀ τ : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 n) x,
    (G τ).inner x v w = (B.T (index c i))⁻¹ *
      (F.S.metric (-(B.T (index c i) * τ))).inner (compare c i x)
        (mfderiv (𝓡 n) (𝓡 n) (compare c i) x v) (mfderiv (𝓡 n) (𝓡 n) (compare c i) x w)

def WindowMetrics (c : Seed B) (σ : ℕ → ℕ)
    (G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) (space c).M) : Prop :=
  (∀ K : Set (space c).M, IsCompact K → ∀ᶠ i in atTop,
    ∃ U : TopologicalSpace.Opens (space c).M, K ⊆ U ∧ PullsBack c (σ i) (G i) U) ∧
  ∀ K : Set (space c).M, IsCompact K → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ τ ∈ Icc (1/2 : ℝ) 2,
      metricDerivNormSupOn K r (G i τ) ((limit c).metric (-τ)) (space c).metric < ε

/-- The regularity estimates are uniform in τ and the same open sets work
for every τ. No choice of a further subsequence is used. -/
theorem window_metrics (c : Seed B) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    ∃ G, WindowMetrics c σ G := by
  let Φ := maps c
  let R := (space c).metric
  have hsrc : SourceIsSigmaCompact Φ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) (Φ.source_open i)
  obtain ⟨bf⟩ := nonempty_bumpFamily Φ
  let G := fun (i : ℕ) (τ : ℝ) => gSeqExt Φ R bf hsrc (diag c (σ i)) (-τ+1)
  have hlarge := ((diag_mono c).comp hσ).tendsto_atTop
  refine ⟨G,?_,?_⟩
  · intro K hK
    have he := DifferentialGeometry.RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback
      Φ R bf hsrc K hK
    filter_upwards [hlarge.eventually he] with i hi
    obtain ⟨U,hU,hKU,hs,hg⟩ := hi
    refine ⟨⟨U,hU⟩,hKU,hs,?_⟩
    intro τ x hx v w
    have h := hg (-τ+1) x hx v w
    change (G i τ).inner x v w = ((B.term (index c (σ i))).metric (-τ+1)).inner
      (compare c (σ i) x) (mfderiv (𝓡 n) (𝓡 n) (compare c (σ i)) x v)
        (mfderiv (𝓡 n) (𝓡 n) (compare c (σ i)) x w) at h
    rw [Train.term,F.dilate_metric,add_sub_cancel_right,mul_neg,scaleMetric_inner] at h
    exact h
  · intro K hK r ε hε
    obtain ⟨N,hN⟩ := bf.grow_cover K hK
    have hc := (full c).smooth_convergence K hK r (-1) (1/2) (by norm_num) ε hε
    filter_upwards [hσ.tendsto_atTop.eventually hc,hlarge.eventually (eventually_ge_atTop N)]
      with i hi hi'
    intro τ ht
    have hr := hi.2 (-τ+1) ⟨by linarith only [ht.2],by linarith only [ht.1]⟩
    have he := restrictPullback_derivNormSupOn_eq Φ R bf hsrc (diag c (σ i)) K r
      (-τ+1) (metric c (-τ+1)) (metric c) rfl (hN _ hi')
    exact he ▸ hr

end Backward
end AncientKRF
end
