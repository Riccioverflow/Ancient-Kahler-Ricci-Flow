import KRFSpacetime.Extract
import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! # Canonical pointed comparison at each fixed backward time

The original train is sampled at Tᵢτ and the limit metric is divided by τ.
The maps are the original diagonal maps restricted to any further subsequence.
-/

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

open DifferentialGeometry.Geometry.Metric.Convergence

variable {τ : ℝ} {σ : ℕ → ℕ}

/-- Rescale the entire comparison by a fixed positive time ratio. -/
def ratioSeq (c : Seed B) (hτ : 0 < τ) : PointedRiemannianSeq.{u} (𝓡 n) where
  obj i := {
    M := M
    basepoint := B.p (index c i)
    metric := slice F 0 (mul_pos (B.pos (index c i)) hτ)
  }

def ratioPoint (c : Seed B) (hτ : 0 < τ) : PointedRiemannianManifold.{u} (𝓡 n) :=
  {space c with metric := scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((limit c).metric (-τ))}

def ratioMaps (c : Seed B) (hτ : 0 < τ) (hσ : StrictMono σ) :
    PointedRiemannianConvergenceMaps (ratioSeq c hτ) (ratioPoint c hτ) σ where
  partialDiffeomorph i := c.compactness.maps.partialDiffeomorph (diag c (σ i))
  source_exhausts := c.compactness.maps.source_exhausts.comp_subseq ((diag_mono c).comp hσ)
  base_mem i := c.compactness.maps.base_mem (diag c (σ i))
  basepoint_map i := c.compactness.maps.basepoint_map (diag c (σ i))

theorem ratio_complete (c : Seed B) (hτ : 0 < τ) : MetricComplete (ratioPoint c hτ) :=
  (RiemannianMetricComplete.scaleMetric
    ((full c).complete (-τ) (neg_lt_zero.mpr hτ)) _ (inv_pos.mpr hτ)).complete

theorem ratio_metric (c : Seed B) (hτ : 0 < τ) (i : ℕ) :
    (ratioSeq c hτ |>.obj i).metric =
      scaleMetric τ⁻¹ (inv_pos.mpr hτ) ((B.term (index c i)).metric (-τ+1)) := by
  change slice F 0 (mul_pos (B.pos (index c i)) hτ) = _
  rw [slice,Train.term,F.dilate_metric,add_sub_cancel_right,mul_neg,zero_sub]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner, mul_inv_rev, mul_assoc]

/-- This supplies exactly the canonical-domain property needed for convergence
of integrals. There is no further compactness extraction here. -/
theorem ratio_convergence (c : Seed B) (hτ : 0 < τ) (hσ : StrictMono σ) :
    ∃ C : MetricConvergenceData (ratioMaps c hτ hσ),
      ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData (ratioMaps c hτ hσ) i := by
  let t := -τ + 1
  obtain ⟨G,hG,he⟩ := local_pullbacks c t (time_shift (neg_lt_zero.mpr hτ))
  let H := fun i => scaleMetric τ⁻¹ (inv_pos.mpr hτ) (G (σ i))
  let P := ratioPoint c hτ
  let Φ := ratioMaps c hτ hσ
  have hc : MetricCInfConvergenceOnCompacts H P.metric P.metric :=
    metricCInfConvOnCompacts_scale_all _ (inv_pos.mpr hτ) _ _ _ (hG.comp_subseq hσ)
  have hloc : ∀ K : Set P.M, IsCompact K → ∀ᶠ i in atTop,
      ∃ U : Set P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Φ.source i ∧
        ∀ x ∈ U, ∀ v w : TangentSpace (𝓡 n) x,
          (H i).inner x v w = ((ratioSeq c hτ).obj (σ i)).metric.inner (Φ.map i x)
            (mfderiv (𝓡 n) (𝓡 n) (Φ.map i) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ.map i) x w) := by
    intro K hK
    filter_upwards [hσ.tendsto_atTop.eventually (he K hK)] with i hi
    obtain ⟨_,U,hU,hKU,hsrc,_,hinner,_⟩ := hi
    refine ⟨U,hU,hKU,hsrc,?_⟩
    intro x hx v w
    rw [ratio_metric c hτ (σ i)]
    exact congrArg (fun r : ℝ => τ⁻¹ * r) (hinner x hx v w)
  obtain ⟨C,hC,_⟩ := exists_canonicalMetricConvergenceData_of_metric_extension Φ H hc hloc
  exact ⟨C,hC⟩

end Backward
end AncientKRF
end
