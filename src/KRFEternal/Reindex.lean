import KRFEternal.Seed

/-!
# Restricting the initial comparison data

First discard all indices except those chosen by metric compactness and a
further extraction. The new compactness datum uses the identity subsequence.
All maps on the fixed source are inherited, including their domains.
-/
noncomputable section
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open Convergence
open scoped Manifold ContDiff
set_option maxHeartbeats 800000

universe u uE uH
namespace AncientKRF
namespace Initial

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  (c : CanonicalMetricCompactness X) {ψ : ℕ → ℕ} (hψ : StrictMono ψ)

def charts (c : CanonicalMetricCompactness X) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    PointedRiemannianConvergenceMaps (X.subseq (c.compactness.subseq ∘ ψ))
      c.compactness.limit id where
  partialDiffeomorph k := c.compactness.maps.partialDiffeomorph (ψ k)
  source_exhausts := by
    let : TopologicalSpace c.compactness.limit.M := c.compactness.limit.topology
    let : ChartedSpace H c.compactness.limit.M := c.compactness.limit.charted
    exact c.compactness.maps.source_exhausts.comp_subseq hψ
  base_mem k := c.compactness.maps.base_mem (ψ k)
  basepoint_map k := c.compactness.maps.basepoint_map (ψ k)

def source (k : ℕ) (D : MetricSourceData c.compactness.maps (ψ k)) :
    MetricSourceData (charts c hψ) k where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := D.pullback_inner

def reindex (c : CanonicalMetricCompactness X) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    CanonicalMetricCompactness (X.subseq (c.compactness.subseq ∘ ψ)) where
  compactness := {
    subseq := id
    strictMono := strictMono_id
    limit := c.compactness.limit
    limit_complete := c.compactness.limit_complete
    maps := charts c hψ
    convergence.metrics := {
      domain := fun k => source c hψ k (c.compactness.convergence.metrics.domain (ψ k))
      converges := by
        intro K hK p ε hε
        obtain ⟨N,hN⟩ := c.compactness.convergence.metrics.converges K hK p ε hε
        exact ⟨N, fun k hk => hN (ψ k) (hk.trans (hψ.id_le k))⟩
    }
  }
  domain_eq_canonical k := by
    exact congrArg (source c hψ k) (c.domain_eq_canonical (ψ k))
  reference_eq_limit k := c.reference_eq_limit (ψ k)
  uniformly_equivalent := by
    obtain ⟨C,hC,h⟩ := c.uniformly_equivalent
    exact ⟨C,hC,fun k => h (ψ k)⟩
  covariant_derivatives_bounded q := by
    obtain ⟨C,hC,h⟩ := c.covariant_derivatives_bounded q
    exact ⟨C,hC,fun k => h (ψ k)⟩

end Initial
end AncientKRF
