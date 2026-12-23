import KRFTrace.Add
import KRFTrace.JetTrace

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
variable [SigmaCompactSpace M]
open ContinuousLinearMap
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
variable {t a : ℝ} {x : M} {w u v : TangentSpace I x}
  {ι : Type*}

def gram (S : SolutionFamily (I := I) (M := M)) (A : ι → ℝ → TF 1)
    (r : ℝ) (y : M) (i j : ι) : ℝ :=
  (S.metric r).inner y (up (S.metric r) (A i r) y) (up (S.metric r) (A j r) y)

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem up_add (g : SmoothRiemannianMetric I M) (A B : TF 1) (x : M) :
    up g (A+B) x = up g A x + up g B x := by
  apply up_unique
  intro y
  change A x (one y) + B x (one y) = _
  rw [up_eval,up_eval,map_add,add_apply]

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem gram_polar (S : SolutionFamily (I := I) (M := M)) (A : ι → ℝ → TF 1) (i j : ι) :
    (fun r y => gram S A r y i j) =
    polar (lengthSq S (A i)) (lengthSq S (A j))
      (lengthSq S (fun r => A i r + A j r)) := by
  funext r y
  simp only [gram,polar,length_eq,up_add,map_add,add_apply]
  rw [(S.metric r).symm y (up _ (A j r) y) (up _ (A i r) y)]
  ring

omit [BoundarylessManifold I M] in
theorem norm_jet {A B : ℝ → TF 1} (h : EternalKappaSolution S J κ)
    (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    (k : Adapted (S.metric t) x t (t-a) w v A B) :
    ScalarJet S t x (lengthSq S A) (2 * (1/(t-a)) * lengthSq S A t x) := by
  have m := k.moveA.norm h.solution (clock a t) (Set.mem_univ t) x e he
  have p : ScalarJet S t x (lengthSq S A)
      (2 * (1/(t-a)) * lengthSq S A t x - 2 * energy (S.metric t) (A t) x e) :=
    ⟨regular_length _ _ _ _,m⟩
  rwa [energy_flat _ _ _ _ k.flat,mul_zero,sub_zero] at p

omit [BoundarylessManifold I M] in
theorem gram_jet {B : ℝ → TF 1} (h : EternalKappaSolution S J κ)
    (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    {F : Idx → ℝ → TF 1}
    (k : ∀ i, Adapted (S.metric t) x t (t-a) (e i) v (F i) B) :
    GramJet S t x (gram S F) (2 * (1/(t-a))) := by
  have p := fun i => norm_jet h e he (k i)
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [gram,up_unique _ _ _ (e i) (k i).left,up_unique _ _ _ (e j) (k j).left,he]
  · intro i j
    have b := polar_jet (p i) (p j) (norm_jet h e he (adapted_add (k i) (k j)))
    rw [← gram_polar S F i j] at b
    convert b using 1
    rw [show gram S F t x i j = _ from congrFun (congrFun (gram_polar S F i j) t) x]
    unfold polar
    ring
  · intro i j
    have c := adapted_add (k i) (k j)
    have q := polar_gradient (p i) (p j) (norm_jet h e he c)
      (gradient_length S t x _ (k i).flat) (gradient_length S t x _ (k j).flat)
      (gradient_length S t x _ c.flat)
    rw [← gram_polar] at q
    exact q


end Harnack.Rigidity
end AncientKRF
