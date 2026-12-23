import KRFTrace.Diagonal

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Rigidity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

local notation "Idx" => Fin (Module.finrank ℝ E)

def jointReaction (S : SolutionFamily (I := I) (M := M)) (q : HarnackClock)
    (x : M) (e f : Idx → TangentSpace I x) (v : TangentSpace I x) (i : Idx) : ℝ :=
  reactionAt S q x e (e i) v + reactionAt S q x f (f i) v

theorem nonneg_trace {D : RealTimeInterval} (hs : IsSolutionOn S D) (q : HarnackClock)
    (ht : q.time ∈ D.regular) (h : IsKahler (S.metric q.time) J)
    (x : M) (e : Module.Basis Idx ℝ (TangentSpace I x)) (l : Idx → ℝ)
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib (S.metric q.time) x (e i) = l i • e i)
    (hn : ∀ i, 0 ≤ l i) (v : TangentSpace I x)
    (hz : ∀ w, 0 ≤ (blocks S q h x).pair (J x) w v) :
    0 ≤ ∑ i, jointReaction S q x e (fun i => J x (e i)) v i := by
  let f := e.map (h.linearEquiv x)
  have hf (i j) : (S.metric q.time).inner x (f i) (f j) =
      if i = j then 1 else 0 := (h.orthogonal x (e i) (e j)).trans (he i j)
  have ho (i) : ricEndoRaisedFib (S.metric q.time) x (f i) = l i • f i := by
    change ricEndoRaisedFib (S.metric q.time) x (J x (e i)) = l i • J x (e i)
    rw [h.ricci_commutes,hl,map_smul]
  change 0 ≤ ∑ i, (reactionAt S q x e (e i) v + reactionAt S q x f (f i) v)
  rw [Finset.sum_add_distrib,traced_reaction hs q ht h x e l he hl,
    traced_reaction hs q ht h x f l hf ho,← mul_add,← Finset.sum_add_distrib]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  rw [← mul_add]
  exact mul_nonneg (hn i) (hz (e i))


end Harnack.Rigidity
end AncientKRF
