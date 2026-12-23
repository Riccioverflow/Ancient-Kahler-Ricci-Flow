import KRFSteady.Square
import KRFSteady.Bound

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

namespace Harnack.Steady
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
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP
open Minimum Ancient Strong
variable [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
  [NeZero (Module.finrank ℝ E)] {p : M}

/- A fixed positive coefficient works for all finite Harnack origins. -/
set_option maxHeartbeats 650000 in
theorem gain (hp : Positive S) (h : EternalKappaSolution S J κ) (peak : ScalarPeak S p)
    (t : ℝ) (x : M) (W : VF I M) (hw : Normal (S.metric t) x W) (z : TangentSpace I x) :
    ∃ a : ℝ, 0 < a ∧ ∀ τ : ℝ, 0 < τ →
      2*a * (-ricciTensor (S.metric t) x z (W x) -
        (S.metric t).inner x (metricCov (S.metric t) (vector S t) x z) (W x) -
        1/(2*τ) * (S.metric t).inner x z (W x))^2 ≤
      0 + (heat S t x S.scalar * (S.metric t).inner x z z) / τ +
        (S.scalar t x * (S.metric t).inner x z z) / τ^2 := by
  let g := S.metric t
  let V := field hp h t
  obtain ⟨a,ha,k⟩ := local_bound hp h t x W
  refine ⟨a,ha,fun τ hτ => ?_⟩
  obtain ⟨b,hb,d,l⟩ := hp.gain h peak t x hτ
  let u := testFun g b V W
  have ux : u x = 0 := by
    change up g b x = V x at hb
    unfold u testFun
    rw [up_eval,dual_one,hb,sub_self]
  have hi := l _ _ (by change a * (u x)^2 = 0; rw [ux]; ring)
    (square S t x (test_smooth g b V W) ux a) (k b V)
  have hz := everywhere h peak hp
  rw [heat_zero S t x hz,hz] at hi
  have dn := directional_sq (h.kahler t) u x z
  unfold u at dn
  rw [test_deriv d V W hw] at dn
  have nn : 0 ≤ g.inner x z z := (euclidean (h.kahler t) x).nonneg z
  refine (mul_le_mul_of_nonneg_left dn (show 0 ≤ 2*a by positivity)).trans ?_
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hi nn).trans_eq
  unfold g
  ring

end Harnack.Steady
end AncientKRF
