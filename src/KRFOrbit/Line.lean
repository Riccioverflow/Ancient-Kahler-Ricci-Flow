import KRFOrbit.Plane
import KRFOrbit.Action
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic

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

namespace Orbit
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
theorem free_line {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (hn : ∀ r, deriv (deriv u) r ≤ 0) (hq : deriv (deriv u) 0 < 0)
    (m : ℝ) : ∃ r, u r < m := by
  by_contra! h
  have d := hu.differentiable (by norm_num)
  have d' := (hu.deriv' (n := 1)).differentiable (by norm_num)
  have anti := antitone_of_deriv_nonpos d' hn
  have z (x : ℝ) : deriv u x = 0 := by
    let a := deriv u x
    let f (s : ℝ) := u s - a * (s-x)
    have df (s) : HasDerivAt f (deriv u s - a) s := by
      have hq1 := (d s).hasDerivAt.sub (((hasDerivAt_id' s).sub_const x).const_mul a)
      rw [mul_one] at hq1
      exact hq1
    have dc : Differentiable ℝ f := fun s => (df s).differentiableAt
    have mx (s : ℝ) : f s ≤ f x := by
      rcases le_total s x with hs | hs
      · apply monotoneOn_of_deriv_nonneg (convex_Iic x) dc.continuous.continuousOn
          (dc.differentiableOn) _ hs (mem_Iic.mpr (le_refl x)) hs
        intro y hy
        rw [(df y).deriv]
        exact sub_nonneg.mpr (anti (interior_subset hy))
      · apply antitoneOn_of_deriv_nonpos (convex_Ici x) dc.continuous.continuousOn
          (dc.differentiableOn) _ (mem_Ici.mpr (le_refl x)) hs hs
        intro y hy
        rw [(df y).deriv]
        exact sub_nonpos.mpr (anti (interior_subset hy))
    by_contra hn'
    let y := (m-u x-1)/a + x
    have f1 := mx y
    have ye : a * (y-x) = m-u x-1 := by
      unfold y
      rw [add_sub_cancel_right,mul_div_cancel₀ _ (show a ≠ 0 from hn')]
    unfold f at f1
    rw [ye,sub_self,mul_zero] at f1
    linarith [h y]
  rw [show deriv u = fun _ => 0 from funext z,deriv_const] at hq
  exact lt_irrefl _ hq

end Orbit
end AncientKRF
