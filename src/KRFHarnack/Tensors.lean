import KRFHarnack.ParallelP
import KRFHarnack.Curry
import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MIdentities
import DifferentialGeometry.Geometry.Metric.TensorInner.OrthonormalBasis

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

def kForm (g : SmoothRiemannianMetric I M) (x : M) : Four (TangentSpace I x) :=
  -cur4 (metricRm04At g x).toMultilinearMap

def pForm (g : SmoothRiemannianMetric I M) (x : M) : Tri (TangentSpace I x) :=
  cur3 (hamiltonPAt g x).toMultilinearMap

def mForm (q : HarnackClock) (g : SmoothRiemannianMetric I M) (x : M) :
    Form (TangentSpace I x) := cur2 (hamiltonMAt q g x).toMultilinearMap

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem kForm_eval (g : SmoothRiemannianMetric I M) (x : M) (a b c d : TangentSpace I x) :
    kForm g x a b c d = paperRm g x a b c d :=
  congrArg Neg.neg (cur4_eval (metricRm04At g x).toMultilinearMap a b c d (vec4 a b c d)
    rfl rfl rfl rfl)

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem pForm_eval (g : SmoothRiemannianMetric I M) (x : M) (a b c : TangentSpace I x) :
    pForm g x a b c = hamiltonPAt g x (vec3 a b c) :=
  cur3_eval (hamiltonPAt g x).toMultilinearMap a b c (vec3 a b c) rfl rfl rfl

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem mForm_eval (g : SmoothRiemannianMetric I M) (x : M) (a b : TangentSpace I x) :
    mForm q g x a b = hamiltonMAt q g x (vec2 a b) :=
  cur2_eval (hamiltonMAt q g x).toMultilinearMap a b (vec2 a b) rfl rfl

def blocks (h : IsKahler (S.metric q.time) J) (x : M) : Data (TangentSpace I x) where
  K := kForm (S.metric q.time) x
  P := pForm (S.metric q.time) x
  M := mForm q (S.metric q.time) x
  skew := by intros; simp only [kForm_eval]; apply (h.identities x).skew
  exchange := by intros; simp only [kForm_eval]; apply (h.identities x).pair
  cyc := by intros; simp only [kForm_eval]; apply (h.identities x).cyclic
  skewP := by intros; simp only [pForm_eval]; apply hamiltonPAt_skew
  cycP := by intros; simp only [pForm_eval]; apply hamiltonPAt_cyclic
  symm := by intros; simp only [mForm_eval]; apply hamiltonMAt_symm S

theorem blocks_compatible (h : IsKahler (S.metric q.time) J) (x : M) :
    Compatible (blocks S q h x) (J x) := by
  refine ⟨h.square x, ?_, ?_⟩
  · intro a b c d
    simp only [blocks,kForm_eval]
    exact (h.identities x).invariant _ _ _ _
  · intro a b c
    simp only [blocks,pForm_eval]
    exact h.hamiltonP_invariant x a b c

end Harnack
end AncientKRF
