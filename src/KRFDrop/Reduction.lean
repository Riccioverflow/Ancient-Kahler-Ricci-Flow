import KRFDrop.Cover

/-! # Strict dimension reduction at infinity. -/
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

open Infinity AtInfinity
open scoped Eternal

/-- The new peak need not be simply connected. Lifting its null
direction to the universal cover forces the first complex line split. -/
theorem PeakFlow.new_null (P : PeakFlow.{u} (𝓡 n) κ) (pos : PositiveRicci P) :
    ∃ Q : PeakFlow.{u} (𝓡 n) κ, ¬ PositiveRicci Q := by
  obtain ⟨B,c,d,b,_,_,_,h,hp⟩ := P.second pos
  let _ : ConnectedSpace (space c).M := c.targetConn
  exact h.cover_with_null hp (AtInfinity.null c d b)

/-- Starting with a normalized peak, one can always obtain another
normalized peak in strictly smaller positive real dimension. -/
theorem PeakFlow.drop (P : PeakFlow.{u} (𝓡 n) κ) :
    ∃ d : ℕ, n = d + 2 ∧ 2 ≤ d ∧ Nonempty (PeakFlow.{u} (𝓡 d) (κ / 4)) := by
  have e : ∃ Q : PeakFlow.{u} (𝓡 n) κ, ¬ PositiveRicci Q := by
    by_cases h : PositiveRicci P
    · exact P.new_null h
    · exact ⟨P,h⟩
  obtain ⟨Q,hQ⟩ := e
  obtain ⟨d,L,hL,_⟩ := Q.plane_alternative.resolve_left hQ
  let Y := (PlaneSplit.lower (P := Q) L).euclidean
  exact ⟨d,by simpa using hL,by simpa using Y.peak.two,⟨Y⟩⟩

end AncientKRF
