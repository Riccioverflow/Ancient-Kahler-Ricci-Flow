import KRFDescent.Chain

/-! # Revised Lemma 3.2 through the positive Ricci factor. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
namespace AncientKRF
open Descent Product
set_option maxHeartbeats 1100000
universe u

attribute [local instance] PeakFlow.topology PeakFlow.charted PeakFlow.smooth PeakFlow.t2
  PeakFlow.sigmaCompact PeakFlow.simply
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- The second paragraph up to the application of [13, Theorem 1.3].
The first flow has the original κ. Every removed complex line has
a recorded splitting isometry and costs a factor four in this bound. -/
theorem AncientFlow.KappaSolution.peak_positive [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ (P : PeakFlow.{u} (𝓡 n) κ) (m r : ℕ) (k : ℝ) (Q : PeakFlow.{u} (𝓡 m) k),
      Splits P Q r ∧ n = m + 2*r ∧ 2 ≤ m ∧ k = κ/4^r ∧ 0 < k ∧ PositiveRicci Q := by
  obtain ⟨P⟩ := h.peak_cover fail
  obtain ⟨m,r,k,Q,t,p⟩ := P.reduction
  exact ⟨P,m,r,k,Q,t,t.indices.1,by simpa using Q.peak.two,t.indices.2,(Q.solution.nc 0).1,p⟩

end AncientKRF
