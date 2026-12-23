import KRFTrace.Sum
import KRFAncient.Peak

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
open ContinuousLinearMap

theorem traced_K (g : SmoothRiemannianMetric I M) (x : M)
    (e : Idx → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (v w : TangentSpace I x) :
    ∑ i, kForm g x (e i) v (e i) w = ricciTensor g x v w := by
  rw [ricciTensor_eq_orthonormal_trace g x v w e he]
  apply Finset.sum_congr rfl
  intro i _
  have a := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have eq : metricRm04StandardAt g x (e i) v w (e i) =
      -metricRm04StandardAt g x (e i) v (e i) w := a.anti_last _ _ _ _
  rw [kForm_eval,paperRm,← eq,eq_inner_riem]
  exact g.symm x _ _

theorem traced_reaction {D : RealTimeInterval} (hs : IsSolutionOn S D) (q : HarnackClock)
    (ht : q.time ∈ D.regular) (h : IsKahler (S.metric q.time) J)
    (x : M) (e : Module.Basis Idx ℝ (TangentSpace I x)) (l : Idx → ℝ)
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    (hl : ∀ i, ricEndoRaisedFib (S.metric q.time) x (e i) = l i • e i)
    (v : TangentSpace I x) :
    (∑ i, reactionAt S q x e (e i) v) =
    2 * ∑ j, l j * (blocks S q h x).test (e j) v := by
  simp only [reactionAt_eq S q hs ht h]
  refine Data.traced_diagonal _ e (fun i => frame_represents _ x e he (e i))
    (frame_represents _ x e he v) ?_
  intro i j
  change (∑ k, kForm (S.metric q.time) x (e k) (e i) (e k) (e j)) = _
  rw [traced_K _ x e he,← inner_ricEndoRaisedFib,hl,map_smul,smul_apply,he,smul_eq_mul]
  split <;> simp


end Harnack.Rigidity
end AncientKRF
