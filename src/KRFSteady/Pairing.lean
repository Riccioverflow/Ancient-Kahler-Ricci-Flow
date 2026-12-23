import KRFStrong.End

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
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

def testFun (g : SmoothRiemannianMetric I M) (b : TF 1) (V W : VF I M) (x : M) : ℝ :=
  b x (one (W x)) - dual g V x (one (W x))

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem test_smooth (g : SmoothRiemannianMetric I M) (b : TF 1) (V W : VF I M) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (testFun g b V W) :=
  (contMDiff_tensor0SField_apply b (fun _ => W)).sub
    (contMDiff_tensor0SField_apply (dual g V) (fun _ => W))

omit [I.Boundaryless] in
theorem test_deriv {b : TF 1} {x : M} {τ : ℝ} (hb : Bend g x τ b) (V W : VF I M)
    (hw : Normal g x W) (z : TangentSpace I x) :
    mvfderiv (I := I) (testFun g b V W) x z =
    -ricciTensor g x z (W x) - g.inner x (metricCov g (fun p => V p) x z) (W x)
      - 1/(2*τ) * g.inner x z (W x) := by
  obtain ⟨D,hd,_⟩ := exists_cov_zero_at_apply (metricCov g) x z
  subst z
  have hd (A : TF 1) : MDifferentiableAt I 𝓘(ℝ,ℝ) (fun p => A p (one (W p))) x :=
    (contMDiff_tensor0SField_apply A (fun _ => W)).mdifferentiableAt (by simp)
  change mvfderiv (I := I) ((fun p => b p (one (W p))) -
    (fun p => dual g V p (one (W p)))) x (D x) = _
  rw [mvfderiv_sub (hd b) (hd (dual g V)),sub_apply,← on_normal_one g b x D W hw,
    ← on_normal_one g (dual g V) x D W hw,hb,dual_d,metricRicci_apply]
  have hr : metricRicciAt g x (vec2 (D x) (W x)) = ricciTensor g x (D x) (W x) :=
    metricRicciAt_apply_eq_ricciTensor g x _ _
  rw [hr]
  ring

omit [I.Boundaryless] [CompleteSpace E] in
theorem test_ricci (g : SmoothRiemannianMetric I M) (b : TF 1) (V W Y : VF I M)
    (hw : ∀ x, ricciSharp g x (Y x) = W x) (x : M) :
    testFun g b V W x = ricciTensor g x (Y x) (up g b x - V x) := by
  rw [testFun,up_eval,dual_one,← inner_ricciSharp,hw,map_sub,g.symm x (W x),g.symm x (W x)]

end Harnack.Steady
end AncientKRF
