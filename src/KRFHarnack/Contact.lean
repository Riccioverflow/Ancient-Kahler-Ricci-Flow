import KRFHarnack.Frame
import KRFHarnack.Quadratic
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MatrixHarnack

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

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable (S : SolutionFamily (I := I) (M := M)) (q : HarnackClock)
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
variable {D : RealTimeInterval} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hamilton's actual evolution array evaluated on the single normalized wedge.
Both W and V are represented by their metric duals. -/
def reactionAt (x : M) (e : ι → TangentSpace I x) (w v : TangentSpace I x) : ℝ :=
  let g := S.metric q.time
  let K := fun i j k l => S.rm04 q.time x (vec4 (e i) (e j) (e l) (e k))
  let P := fun i j k => hamiltonPField g x (vec3 (e i) (e j) (e k))
  let N := fun i j => hamiltonMOriginField q.origin q.time g x (vec2 (e i) (e j))
  let X := fun i => g.inner x w (e i)
  let Y := fun i => g.inner x v (e i)
  hamiltonBlockJ K P N (wedge X Y) X + hamiltonBlockSigmaSquare K P (wedge X Y) X

omit [DecidableEq ι] in
theorem reactionAt_eq (hs : IsSolutionOn S D) (ht : q.time ∈ D.regular)
    (h : IsKahler (S.metric q.time) J) (x : M) (e : ι → TangentSpace I x)
    (w v : TangentSpace I x) :
    reactionAt S q x e w v = (blocks S q h x).exactBlock e
      (fun i => (S.metric q.time).inner x w (e i)) (fun i => (S.metric q.time).inner x v (e i)) := by
  let g := S.metric q.time
  have k (a b c d : TangentSpace I x) :
      kForm g x a b c d = S.rm04 q.time x (vec4 a b d c) := by
    rw [kForm_eval,paperRm]
    have t := mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
    have e' : metricRm04StandardAt g x a b d c = -metricRm04StandardAt g x a b c d :=
      t.anti_last _ _ _ _
    rw [← e']
    simp only [metricRm04StandardAt,tensor04StandardAt,SolutionFamily.rm04,metricRm04_apply,g]
  have n : hamiltonMOriginField q.origin q.time g x = hamiltonMAt q g x :=
    hamiltonMField_apply S hs q ht x
  dsimp only [g] at k n
  unfold Data.exactBlock hamiltonBlockExactEvolution
  rw [hamiltonBlock_pre_square_eq_j_add_sigma_square]
  simp only [reactionAt, blocks, k, pForm_eval, mForm_eval, hamiltonPField_apply, n]

/-- The pointwise exact reaction at a contact in the cone of paired tests.
No curvature operator inequality is used. -/
theorem contact (hs : IsSolutionOn S D) (ht : q.time ∈ D.regular)
    (h : IsKahler (S.metric q.time) J) (x : M)
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric q.time).inner x (e i) (e j) = if i = j then 1 else 0)
    (w v : TangentSpace I x)
    (pos : ∀ u z, 0 ≤ (blocks S q h x).pair (J x) u z)
    (zero : (blocks S q h x).pair (J x) w v = 0) :
    0 ≤ reactionAt S q x e w v + reactionAt S q x e (J x w) v := by
  rw [reactionAt_eq S q hs ht h,reactionAt_eq S q hs ht h]
  exact Data.paired_exact _ (frame_skew h x e he) (blocks_compatible S q h x)
    (frame_represents _ x e he w) (frame_represents _ x e he (J x w))
    (frame_represents _ x e he v) pos zero

end Harnack
end AncientKRF
