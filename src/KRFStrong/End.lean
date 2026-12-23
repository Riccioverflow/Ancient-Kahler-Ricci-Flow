import KRFStrong.Equality
import KRFAncient.End

/-! # Revised Lemma 3.2 through Harnack equality at all points and times. -/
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

/-- Revised Lemma 3.2 through equality in the paired Harnack inequality.
The point of equality is preserved through all dimension reductions. -/
theorem AncientFlow.KappaSolution.peak_equality [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    ∃ (P : PeakFlow.{u} (𝓡 n) κ) (m r : ℕ) (k : ℝ) (Q : PeakFlow.{u} (𝓡 m) k),
      Splits P Q r ∧ n = m + 2*r ∧ 2 ≤ m ∧ k = κ/4^r ∧ 0 < k ∧ PositiveRicci Q ∧
      Harnack.Strong.Equality Q.S Q.solution Q.p := by
  obtain ⟨P,m,r,k,Q,l,d,b,w,z,i⟩ := h.peak_positive fail
  have : NeZero m := ⟨by omega⟩
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
    simpa using (inferInstance : NeZero m)
  exact ⟨P,m,r,k,Q,l,d,b,w,z,i,Harnack.Strong.equality_all Q.solution Q.peak i⟩

end AncientKRF
