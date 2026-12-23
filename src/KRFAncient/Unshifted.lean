import KRFHeight.Exhaust
import DifferentialGeometry.Analysis.Calculus.AncientLimit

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

namespace Harnack.Ancient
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

def mbar (g : SmoothRiemannianMetric I M) (x : M) : Form (TangentSpace I x) :=
  cur2 (hamiltonMbarAt g x).toMultilinearMap

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem mbar_eval (g : SmoothRiemannianMetric I M) (x : M) (w v : TangentSpace I x) :
    mbar g x w v = hamiltonMbarAt g x (vec2 w v) :=
  cur2_eval (hamiltonMbarAt g x).toMultilinearMap w v (vec2 w v) rfl rfl

def unshifted (g : SmoothRiemannianMetric I M) (h : IsKahler g J) (x : M) :
    Data (TangentSpace I x) where
  K := kForm g x
  P := pForm g x
  M := mbar g x
  skew := by intros; simp only [kForm_eval]; apply (h.identities x).skew
  exchange := by intros; simp only [kForm_eval]; apply (h.identities x).pair
  cyc := by intros; simp only [kForm_eval]; apply (h.identities x).cyclic
  skewP := by intros; simp only [pForm_eval]; apply hamiltonPAt_skew
  cycP := by intros; simp only [pForm_eval]; apply hamiltonPAt_cyclic
  symm := by intros; simp only [mbar_eval]; apply hamiltonMbarAt_symm

theorem compatible (h : IsKahler g J) (x : M) : Compatible (unshifted g h x) (J x) := by
  refine ⟨h.square x,?_,?_⟩
  · intro a b c d
    simp only [unshifted,kForm_eval]
    exact (h.identities x).invariant _ _ _ _
  · intro a b c
    simp only [unshifted,pForm_eval]
    exact h.hamiltonP_invariant x a b c

theorem shifted_test (S : SolutionFamily (I := I) (M := M))
    {a t : ℝ} (ht : a < t) (h : IsKahler (S.metric t) J) (x : M) (w v : TangentSpace I x) :
    (blocks S (clock a t) h x).test w v =
      (unshifted (S.metric t) h x).test w v + ricciTensor (S.metric t) x w w / (2*(t-a)) := by
  simp only [Data.test,blocks,unshifted,mbar_eval,mForm_eval,hamiltonMAt,clock_elapsed ht,
    metricRicci_apply]
  change (hamiltonMbarAt (S.metric t) x (vec2 w w) + 1/(2*(t-a))*metricRicciAt (S.metric t) x (vec2 w w)) +
    2 * pForm (S.metric t) x w v w + kForm (S.metric t) x w v w v = _
  rw [metricRicciAt_apply_eq_ricciTensor]
  ring

theorem shifted_pair (S : SolutionFamily (I := I) (M := M))
    {a t : ℝ} (ht : a < t) (h : IsKahler (S.metric t) J) (x : M) (w v : TangentSpace I x) :
    (blocks S (clock a t) h x).pair (J x) w v =
      (unshifted (S.metric t) h x).pair (J x) w v + ricciTensor (S.metric t) x w w / (t-a) := by
  rw [Data.pair,Data.pair,shifted_test S ht,shifted_test S ht,h.ricci_J_diag]
  field_simp
  ring

end Harnack.Ancient
end AncientKRF
