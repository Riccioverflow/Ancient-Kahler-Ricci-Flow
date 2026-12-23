import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps

/-!
# Subsequences preserve the complete smooth convergence certificate

All pullbacks and their domain metrics are kept. The uniform estimates
on closed subintervals are inherited by the cofinal index map.
-/
noncomputable section
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open scoped Manifold ContDiff Topology

namespace AncientKRF.Eternal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : PointedFlowSeq (I := I)} {P : PointedRiemannianManifold (I := I)}
  {σ φ : ℕ → ℕ} {Φ : PointedCGHMaps X P σ} {L : PointedFlowData (I := I) X.D}

def domainAlong (h : StrictMono φ) (k : ℕ) (D : SourceDomainMetricData Φ (φ k)) :
    SourceDomainMetricData (Φ.compSubseq φ h) k where
  topology := D.topology
  charted := D.charted
  t2 := D.t2
  smooth := D.smooth
  sigmaCompact := D.sigmaCompact
  limitMetric := D.limitMetric
  pullbackMetric := D.pullbackMetric
  referenceMetric := D.referenceMetric
  limitMetricFamily := D.limitMetricFamily
  compact_preimage := D.compact_preimage
  limit_inner := D.limit_inner
  pullback_inner := D.pullback_inner

def along (C : SmoothCGHConverges X L σ) (h : StrictMono φ) :
    SmoothCGHConverges X L (σ ∘ φ) where
  spatial := {
    maps := C.spatial.maps.compSubseq φ h
    metrics := {
      domain := fun k => domainAlong h k (C.spatial.metrics.domain (φ k))
      converges := by
        intro K hK p t ht ε hε
        obtain ⟨N,hN⟩ := C.spatial.metrics.converges K hK p t ht ε hε
        exact ⟨N, fun k hk => hN (φ k) (hk.trans (h.id_le k))⟩
    }
  }
  metric_converges t ht x v w := (C.metric_converges t ht x v w).comp h.tendsto_atTop
  scalar_converges t ht x := (C.scalar_converges t ht x).comp h.tendsto_atTop
  ricci_converges t ht x v w := (C.ricci_converges t ht x v w).comp h.tendsto_atTop
  ricciNorm_converges t ht x := (C.ricciNorm_converges t ht x).comp h.tendsto_atTop
  spacetime := {
    converges_on_windows := by
      intro K hK p a b hab ε hε
      obtain ⟨N,hN⟩ := C.spacetime.converges_on_windows K hK p a b hab ε hε
      exact ⟨N, fun k hk => hN (φ k) (hk.trans (h.id_le k))⟩
  }

end AncientKRF.Eternal
