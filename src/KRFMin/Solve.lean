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

namespace Harnack.Minimum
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
open Set Filter Jets Ancient DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

open ContinuousLinearMap

def Positive (S : SolutionFamily (I := I) (M := M)) : Prop :=
  ∀ t x (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor (S.metric t) x v v

/-- The sign agrees with Q(V) = ∂R - 2 dR(V) + 2 Ric(V,V). -/
def vector (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) : TangentSpace I x :=
  (1/2 : ℝ) • (ricciSharp (S.metric t) x).inverse (gradientFun (S.metric t) (S.scalar t) x)

def least (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M) : ℝ :=
  traceValue S t x (vector S t x)

omit [I.Boundaryless] [CompleteSpace E] in
theorem Positive.invertible (hp : Positive S) (t : ℝ) (x : M) :
    (ricciSharp (S.metric t) x).IsInvertible := by
  let A := ricciSharp (S.metric t) x
  have hin : Function.Injective A.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have h := hp t x v hn
    change ricciSharp (S.metric t) x v = 0 at hv
    rw [← inner_ricciSharp,hv,map_zero,zero_apply] at h
    exact lt_irrefl _ h
  have bij := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hin
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hin,bij⟩).toContinuousLinearEquiv,rfl⟩

omit [I.Boundaryless] in
theorem Positive.stationary (hp : Positive S) (t : ℝ) (x : M) (v : TangentSpace I x) :
    differential1FormFun (I := I) (S.scalar t) x (one v) =
      2 * ricciTensor (S.metric t) x (vector S t x) v := by
  change differential1FormFun (I := I) (S.scalar t) x (fun _ : Fin 1 => v) = _
  rw [differential1FormFun_apply_eq_inner_gradientFun (S.metric t), ← inner_ricciSharp,
    vector,map_smul,(hp.invertible t x).self_apply_inverse,map_smul,smul_apply,smul_eq_mul]
  ring

omit [I.Boundaryless] in
theorem Positive.complete (hp : Positive S) (t : ℝ) (x : M) (v : TangentSpace I x) :
    traceValue S t x v =
    least S t x + 2 * ricciTensor (S.metric t) x (v - vector S t x) (v - vector S t x) := by
  unfold least traceValue
  rw [hp.stationary,hp.stationary]
  simp only [map_sub,sub_apply,ricciTensor_symm (S.metric t) x v (vector S t x)]
  ring

omit [I.Boundaryless] in
theorem Positive.minimum (hp : Positive S) (t : ℝ) (x : M) (v : TangentSpace I x) :
    least S t x ≤ traceValue S t x v ∧
    (traceValue S t x v = least S t x ↔ v = vector S t x) := by
  by_cases h : v = vector S t x
  · subst v
    exact ⟨le_rfl,iff_of_true rfl rfl⟩
  have k := hp t x (v - vector S t x) (sub_ne_zero.mpr h)
  have g : least S t x < traceValue S t x v := by rw [hp.complete]; linarith
  exact ⟨g.le, iff_of_false g.ne' h⟩

theorem Positive.peak [SigmaCompactSpace M] {p : M} {h : EternalKappaSolution S J κ}
    (hp : Positive S) (hs : Sharp S h p) :
    least S 0 p = 0 ∧ vector S 0 p = 0 := by
  have k := hp.minimum 0 p 0
  have z : least S 0 p = 0 := le_antisymm (k.1.trans_eq hs.peak) (hs.trace _ _ _)
  exact ⟨z,(k.2.mp (hs.peak.trans z.symm)).symm⟩


end Harnack.Minimum
end AncientKRF
