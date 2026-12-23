import KRFAncient.Unshifted
import KRFHarnack.ScalarContact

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

def traceValue (S : SolutionFamily (I := I) (M := M)) (t : ℝ) (x : M)
    (v : TangentSpace I x) : ℝ :=
  deriv (fun r => S.scalar r x) t -
    2 * differential1FormFun (I := I) (S.scalar t) x (one v) +
    2 * ricciTensor (S.metric t) x v v

omit [I.Boundaryless] in
theorem trace_shift (S : SolutionFamily (I := I) (M := M)) {a t : ℝ}
    (ht : a < t) (x : M) (v : TangentSpace I x) :
    scalarTest S (clock a t) x v = traceValue S t x v + S.scalar t x / (t-a) := by
  rw [scalarTest,clock_elapsed ht]
  simp only [clock,traceValue]
  ring

theorem trace_eq {D : RealTimeInterval} (hs : IsSolutionOn S D) {t : ℝ} (ht : t ∈ D.regular)
    (h : IsKahler (S.metric t) J) (x : M)
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (he : ∀ i j, (S.metric t).inner x (e i) (e j) = if i = j then 1 else 0)
    (v : TangentSpace I x) :
    ∑ i, (unshifted (S.metric t) h x).pair (J x) (e i) v = traceValue S t x v := by
  have h0 : t-1 < t := sub_lt_self t zero_lt_one
  have k := trace_pair S (clock (t-1) t) hs ht h x e he v
  have hsc : S.scalar t x = ∑ i, ricciTensor (S.metric t) x (e i) (e i) :=
    metricScalarAt_eq_sum_ricciTensor_orthonormal (S.metric t) e he
  simp only [shifted_pair S h0 h,Finset.sum_add_distrib,← Finset.sum_div,
    trace_shift S h0,← hsc] at k
  exact add_right_cancel k

variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

theorem paired_nonneg (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (t : ℝ) (x : M) (w v : TangentSpace I x) :
    0 ≤ (unshifted (S.metric t) (h.kahler t) x).pair (J x) w v := by
  apply hamilton_ancient_trace_limit (t := t) (c := ricciTensor (S.metric t) x w w)
  · intro a ha
    rw [← shifted_pair S ha]
    exact Height.finite h hp ha x w v
  · rw [← metricRicciAt_apply_eq_ricciTensor]
    exact ricci_nonneg (h.kahler t) x (h.bk t x) w

theorem equality (h : EternalKappaSolution S J κ) (hp : ScalarPeak S p)
    (t : ℝ) (x : M) (v : TangentSpace I x) :
    0 ≤ traceValue S t x v ∧
      (traceValue S t x v = 0 ↔
        ∀ w, (unshifted (S.metric t) (h.kahler t) x).pair (J x) w v = 0) := by
  obtain ⟨e,_,he,_⟩ := (h.kahler t).ricci_eigenframe x (h.bk t x)
  rw [← trace_eq h.solution (Set.mem_univ t) (h.kahler t) x e he v]
  have pos := fun w => paired_nonneg h hp t x w v
  exact ⟨Finset.sum_nonneg fun _ _ => pos _,
    Data.all_null _ _ _ e pos, fun hz => Finset.sum_eq_zero fun _ _ => hz _⟩

end Harnack.Ancient
end AncientKRF
