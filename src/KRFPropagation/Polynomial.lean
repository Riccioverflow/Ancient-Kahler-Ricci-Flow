import KRFScaleLower
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.Laplacian

/-! # A polynomial upper support for the reciprocal square in the scalar barrier -/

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

namespace Propagation
open Harnack Harnack.Height Harnack.Jets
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
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 600000

def poly (b : ℝ) := 3 + (-2)*b + 16*(b-1)^2

theorem poly_one : poly 1 = 1 := by norm_num [poly]

theorem poly_majorant {b : ℝ} (h : 1/2 ≤ b) : 1 ≤ poly b * b^2 := by
  have hp : 0 ≤ 16*b^2-2*b-1 := by nlinarith
  unfold poly
  nlinarith only [mul_nonneg (sq_nonneg (b-1)) hp]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem scale (j : ScalarJet S t x f r) (c : ℝ) :
    ScalarJet S t x (fun s y => c * f s y) (c*r) := by
  simpa only [zero_mul, zero_add] using
    j.weight (fun _ => c) (hasDerivAt_const t c)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem slope_scale {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    (h : Regular g x u) (c : ℝ) :
    slopeSq g (fun y => c * u y) x = c^2 * slopeSq g u x := by
  have hc := (regular_of_smooth g x (contMDiff_const (c := c))).first.self_of_nhds
  simp only [slopeSq, gradientFun_mul _ hc h.first.self_of_nhds,gradientFun_const,
    smul_zero, add_zero, map_smul,smul_apply,smul_eq_mul]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem poly_jet (j : ScalarJet S t x f r) (h : f t x = 1) :
    ScalarJet S t x (fun s y => poly (f s y))
      (-2*r-32*slopeSq (S.metric t) (f t) x) := by
  obtain ⟨k,hk⟩ := offset j
  have z := ((constant S x t 3).add (scale j (-2))).add (scale (square k) 16)
  rw [hk,h] at z
  convert z using 1
  · rfl
  ring
end Propagation
end AncientKRF
