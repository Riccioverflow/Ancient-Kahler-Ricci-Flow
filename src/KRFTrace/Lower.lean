import KRFTrace.Frame
import KRFTrace.Paired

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
open Data
variable [SigmaCompactSpace M]

theorem mixed_eq (h : EternalKappaSolution S J κ) {a t : ℝ} (ht : a < t)
    {A C : Idx → ℝ → TF 1} (hr : ∀ i s, Rot J (A i s) (C i s))
    (B : ℝ → TF 1) (x : M) (i j : Idx) :
    mixedVal S a A C B t x i j =
      paired (J x) ((blocks S (clock a t) (h.kahler t) x).shiftM
        (up (S.metric t) (B t) x)) (up (S.metric t) (A i t) x) (up (S.metric t) (A j t) x) := by
  by_cases h0 : i = j
  · subst j
    rw [mixedVal,ite_eq_left rfl,zval_eq h ht (hr i),pair_shiftM]
  rw [mixedVal,ite_eq_right h0,polar,zval_eq h ht (rot_add (hr i) (hr j)),zval_eq h ht (hr i),
    zval_eq h ht (hr j),up_add,pair_shiftM,pair_shiftM,pair_shiftM]
  let T := blocks S (clock a t) (h.kahler t) x
  have hs := paired_symm (J := J x) _ (T.shift (up (S.metric t) (B t) x)).symm
    (up (S.metric t) (A j t) x) (up (S.metric t) (A i t) x)
  simp only [map_add,LinearMap.add_apply]
  dsimp only [T,shift] at hs
  rw [hs]
  ring

variable [ConnectedSpace M] [T2Space (TangentBundle I M)] [NeZero (Module.finrank ℝ E)]

theorem polynomial_ge {p : M} (h : EternalKappaSolution S J κ)
    (hp : ScalarPeak S p) {a t : ℝ} (ht : a < t)
    {A C : Idx → ℝ → TF 1} (hr : ∀ i s, Rot J (A i s) (C i s))
    (B : ℝ → TF 1) (x : M) :
    correction (gram S A t x) *
        (Ancient.traceValue S t x (up (S.metric t) (B t) x) + S.scalar t x / (t-a)) ≤
      polynomial (gram S A t x) (mixedVal S a A C B t x) := by
  obtain ⟨e,_,he,_⟩ := (h.kahler t).ricci_eigenframe x (h.bk t x)
  let T := blocks S (clock a t) (h.kahler t) x
  let v := up (S.metric t) (B t) x
  let Z := paired (J x) (T.shiftM v)
  have hz (w) : 0 ≤ Z w w := by
    change 0 ≤ paired (J x) (T.shiftM v) w w
    rw [← pair_shiftM]
    exact Height.finite h hp ht x w v
  have tr : (∑ i, Z (e i) (e i)) = Ancient.traceValue S t x v + S.scalar t x / (t-a) := by
    have j := trace_pair S (clock a t) h.solution (Set.mem_univ _) (h.kahler t) x e he v
    simp only [pair_shiftM,Ancient.trace_shift S ht] at j
    exact j
  have ip1 (i) : ip (S.metric t) x (e i) (e i) = 1 := (he i i).trans (ite_eq_left rfl)
  have u := gram_le Z (ip (S.metric t) x) (paired_symm _ (T.shift v).symm)
    hz ((S.metric t).symm x) (frame_represents _ x e he)
    (fun i => up (S.metric t) (A i t) x)
  simp only [ip1,tr] at u
  rw [show mixedVal S a A C B t x =
      (fun i j => Z (up (S.metric t) (A i t) x) (up (S.metric t) (A j t) x)) from
      funext fun i => funext fun j => mixed_eq h ht hr B x i j]
  exact u


end Harnack.Rigidity
end AncientKRF
