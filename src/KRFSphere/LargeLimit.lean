import KRFSphere.PositiveDirections

/-! # A noncompact nonflat limit over an exact target has at least six real dimensions -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Sphere
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open Product DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply
attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact


open Dolbeault

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) X} {B : TangentJ 𝓘(ℝ,E) X}
  {V : ℕ → TangentJ 𝓘(ℝ,E) M}

theorem Curved.large_limit [ConnectedSpace M] (hs : Curved g J) (hn : ¬CompactSpace M)
    (hq : Exact q B) (hj : ∀ x v, B x (B x v) = -v)
    (hv : Parallel.SmoothCharts V J)
    {seq : ℕ → PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) M X ∞} (hl : Compared V B seq) :
    6 ≤ Module.finrank ℝ E := by
  obtain ⟨_,hd,hk,_⟩ := hs.positive_directions hn hq hj hv hl
  omega

end AncientKRF.Sphere
end
