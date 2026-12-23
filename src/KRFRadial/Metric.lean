import KRFRadial.Chart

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

namespace Radial
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Harnack Harnack.Steady Harnack.Minimum
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} {X : SmoothField I M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
theorem ricci_diag (hk : IsKahler g J) (x : M) (hb : BKAt g J x)
    (u : TangentSpace I x) :
    ricciTensor g x u u ≤ metricScalarAt g x * g.inner x u u := by
  obtain ⟨e,b,he,hb',h0,bs⟩ := hk.ricci_eigenframe x hb
  have expand (k : TangentSpace I x →ₗ[ℝ] ℝ) :
      k u = ∑ i, g.inner x u (e i) * k (e i) := by
    have t := congrArg k (e.sum_repr u)
    simp only [map_sum,map_smul,smul_eq_mul,Metric.basis_repr_eq_inner_of_orthonormal g e he] at t
    exact t.symm
  have a : ricciTensor g x u u = ∑ i, g.inner x u (e i) * ricciTensor g x u (e i) :=
    expand (ricciTensor g x u).toLinearMap
  have c : g.inner x u u = ∑ i, g.inner x u (e i) * g.inner x u (e i) :=
    expand (g.inner x u).toLinearMap
  rw [a,c,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have d : b i ≤ metricScalarAt g x := bs ▸
    Finset.single_le_sum (s := Finset.univ) (f := b) (fun j _ => h0 j) (Finset.mem_univ i)
  rw [ricciTensor_symm,← inner_ricciSharp,sharp_eq_raised,hb',map_smul,smul_apply,smul_eq_mul,
    g.symm x (e i)]
  nlinarith only [mul_le_mul_of_nonneg_right d (sq_nonneg (g.inner x u (e i)))]

end Radial
end AncientKRF
