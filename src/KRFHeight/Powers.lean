import KRFLocal.Charts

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

namespace Harnack.Height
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

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem constant (S : SolutionFamily (I := I) (M := M)) (x : M) (t c : ℝ) :
    ScalarJet S t x (fun _ _ => c) 0 := by
  refine ⟨regular_of_smooth _ _ contMDiff_const,(hasDerivAt_const t c).differentiableAt.hasDerivAt,?_⟩
  change deriv (fun _ : ℝ => c) t - laplacian (metricCov (S.metric t)) (S.metric t) (fun _ => c) x = 0
  rw [deriv_const,laplacian_const,sub_zero]

def slopeSq (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :=
  g.inner x (gradientFun g f x) (gradientFun g f x)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem square (j : ScalarJet S t x f r) :
    ScalarJet S t x (fun s y => f s y ^ 2)
      (2 * f t x * r - 2 * slopeSq (S.metric t) (f t) x) := by
  have d := j.eqn.1.pow 2
  refine ⟨?_,d.differentiableAt.hasDerivAt,?_⟩
  · simp only [sq]; exact j.reg.mul j.reg
  have eq : Family.laplacianAt (flowG S) t (fun y => f t y ^ 2) x =
      f t x * Family.laplacianAt (flowG S) t (f t) x +
      f t x * Family.laplacianAt (flowG S) t (f t) x + 2 * slopeSq (S.metric t) (f t) x := by
    simp only [sq]
    exact laplacian_mul_at (metricCov (S.metric t)) _ j.reg.first j.reg.first j.reg.grad j.reg.grad
  rw [← j.eqn.2]
  unfold heat
  erw [eq,d.deriv]
  norm_num
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem square_slope {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    (h : Regular g x u) :
    slopeSq g (fun y => u y ^ 2) x = 4 * u x ^ 2 * slopeSq g u x := by
  simp only [slopeSq,sq,gradientFun_mul _ h.first.self_of_nhds h.first.self_of_nhds,
    map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem offset (j : ScalarJet S t x f r) :
    ScalarJet S t x (fun s y => f s y - 1) r ∧
      slopeSq (S.metric t) (fun y => f t y - 1) x = slopeSq (S.metric t) (f t) x := by
  constructor
  · simpa only [add_zero,sub_eq_add_neg] using j.add (constant S x t (-1))
  · have h := (constant S x t (-1)).reg.first.self_of_nhds
    simp only [sub_eq_add_neg,slopeSq,gradientFun_add _ j.reg.first.self_of_nhds h,
      gradientFun_const,add_zero]

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem quartic (j : ScalarJet S t x f r) :
    ScalarJet S t x (fun s y => 1 + (f s y - 1)^4)
      (4*(f t x-1)^3*r - 12*(f t x-1)^2*slopeSq (S.metric t) (f t) x) := by
  obtain ⟨k,h⟩ := offset j
  have l := (constant S x t 1).add (square (square k))
  rw [square_slope k.reg,h] at l
  convert l using 1
  · funext s y; ring
  · ring

end Harnack.Height
end AncientKRF
