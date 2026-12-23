import KRFFields.Nullity
import KRFFields.Killing
import KRFFields.Holomorphic
import KRFSplitting.Distribution

/-! # Forward preservation of parallel fields in the original time identifications. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}
variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]

theorem EternalKappaSolution.parallel_later (h : EternalKappaSolution S J κ)
    {a b : ℝ} (hab : a ≤ b) (X : SmoothField I M)
    (hp : ParallelField (S.metric a) X) : ParallelField (S.metric b) X := by
  have k := h.kahler a
  exact hp.of_killing_pair k (h.kahler b) (h.killing_later hab X hp)
    (h.killing_later hab (k.rotate X) (k.rotate_parallel hp))

open DifferentialGeometry.Geometry.Curvature
theorem EternalKappaSolution.null_later (h : EternalKappaSolution S J κ)
    {a b : ℝ} (hab : a ≤ b) (X : SmoothField I M)
    (hp : ParallelField (S.metric a) X) (x : M) :
    X x ∈ (ricciSharp (S.metric b) x).ker := by
  rw [(h.kahler b).sharp_null_iff x (h.bk b x)]
  exact (h.parallel_later hab X hp).ricci_null (h.kahler b) x (h.bk b x)

end AncientKRF
