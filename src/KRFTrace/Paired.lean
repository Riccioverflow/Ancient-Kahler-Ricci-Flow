import KRFTrace.Add
import KRFTrace.Scalar
import KRFTrace.Rotated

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

def zval (S : SolutionFamily (I := I) (M := M)) (a : ℝ) (A C B : ℝ → TF 1)
    (r : ℝ) (y : M) : ℝ :=
  value S a A B r y + value S a C B r y

def mixedVal (S : SolutionFamily (I := I) (M := M)) (a : ℝ)
    (A C : Idx → ℝ → TF 1) (B : ℝ → TF 1) (r : ℝ) (y : M) (i j : Idx) : ℝ :=
  if i = j then zval S a (A i) (C i) B r y else
    polar (zval S a (A i) (C i) B) (zval S a (A j) (C j) B)
      (zval S a (fun s => A i s + A j s) (fun s => C i s + C j s) B) r y

variable [SigmaCompactSpace M]

theorem zval_eq (h : EternalKappaSolution S J κ) {a t : ℝ} (ht : a < t)
    {A C : ℝ → TF 1} (hr : ∀ s, Rot J (A s) (C s)) (B : ℝ → TF 1) (x : M) :
    zval S a A C B t x =
    (blocks S (clock a t) (h.kahler t) x).pair (J x)
      (up (S.metric t) (A t) x) (up (S.metric t) (B t) x) := by
  have eq (F : ℝ → TF 1) : value S a F B t x =
      (blocks S (clock a t) (h.kahler t) x).test
        (up (S.metric t) (F t) x) (up (S.metric t) (B t) x) := by
    have j := value_test h.solution (clock a t) (Set.mem_univ _) (h.kahler t) x F B
    rw [clock_origin ht] at j
    exact j
  rw [zval,eq,eq,up_turn (h.kahler t) (hr t)]
  rfl

theorem mixed_jet (h : EternalKappaSolution S J κ) {a t : ℝ} (ht : a < t)
    (x : M) (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    {v : TangentSpace I x} {A C : Idx → ℝ → TF 1} {B : ℝ → TF 1}
    (k : ∀ i, Adapted (S.metric t) x t (t-a) (e i) v (A i) B)
    (hr : ∀ i r, Rot J (A i r) (C i r)) :
    ∃ R : Idx → Idx → ℝ, (∀ i j, ScalarJet S t x
        (fun r y => mixedVal S a A C B r y i j) (R i j)) ∧
      ∀ i, R i i = jointReaction S (clock a t) x e (fun l => J x (e l)) v i := by
  let f := e.map ((h.kahler t).linearEquiv x)
  have hf (i j) : (S.metric t).inner x (f i) (f j) =
      if i = j then 1 else 0 := ((h.kahler t).orthogonal x (e i) (e j)).trans (he i j)
  let b i := jointReaction S (clock a t) x e (fun l => J x (e l)) v i
  have single (i) : ScalarJet S t x (zval S a (A i) (C i) B) (b i) :=
    ((k i).scalar h ht x e he).add (((k i).turn (h.kahler t) (hr i)).scalar h ht x f hf)
  have both (i j) := (adapted_add (k i) (k j)).scalar h ht x e he
  have joint (i j) := (both i j).add (((adapted_add (k i) (k j)).turn (h.kahler t)
    (rot_add (hr i) (hr j))).scalar h ht x f hf)
  have p (i j) : ∃ r, ScalarJet S t x (fun s y => mixedVal S a A C B s y i j) r ∧
      (i = j → r = b i) := by
    by_cases hj : i = j
    · subst j
      refine ⟨b i,?_,fun _ => rfl⟩
      simpa only [mixedVal,ite_true] using single i
    · simp only [mixedVal,ite_eq_right hj]
      exact ⟨_,polar_jet (single i) (single j) (joint i j),fun l => (hj l).elim⟩
  choose R m n using p
  exact ⟨R,m,fun i => n i i rfl⟩


end Harnack.Rigidity
end AncientKRF
