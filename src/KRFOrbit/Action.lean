import KRFOrbit.Fixed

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
omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem isometric (hc : Complete X) (hk : KillingField g X)
    (t : ℝ) (x : M) (u v : TangentSpace I x) :
    g.inner (act hc t x) (mfderiv I I (act hc t) x u) (mfderiv I I (act hc t) x v) =
    g.inner x u v := by
  let P (s : ℝ) :=
    g.inner (act hc s x) (mfderiv I I (act hc s) x u) (mfderiv I I (act hc s) x v)
  have zero (r : ℝ) : HasDerivAt P 0 r := by
    let F (s : ℝ) := act hc (s + (r-1))
    have hode : ∀ y : M, ∀ s ∈ Ioo (0 : ℝ) 2,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun a : ℝ => F a y) (Ici (0 : ℝ)) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (F s y))) := by
      intro y s _
      exact (((curveAt_integralCurve X hc y).comp_add (r-1)) s).hasMFDerivWithinAt
    have hj : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => F q.1 q.2) := by
      have hi : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : ℝ × M => (q.1 + (r-1), q.2)) :=
        (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
      exact (contMDiff_globalFlow_joint_of_complete X X.contMDiff hc).comp hi
    have d := (flow_metric_pairing_hasDerivWithinAt g (fun _ => X) 2 F hode
      hj.contMDiffOn 1 (by norm_num) x u v).hasDerivAt (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))
    rw [cartan_formula_for_lie_deriv_metric, hk] at d
    have dp : HasDerivAt (fun s => P (s+(r-1))) 0 (r-(r-1)) := by
      rw [show r-(r-1)=1 by ring]
      exact d
    have e := dp.comp r ((hasDerivAt_id' r).sub_const (r-1))
    simpa only [Function.comp_def,sub_add_cancel,zero_mul] using e
  have eq := is_const_of_deriv_eq_zero (fun r => (zero r).differentiableAt)
    (fun r => (zero r).deriv) t 0
  refine eq.trans ?_
  have hi : (act hc 0 : M → M) = id := funext (curveAt_zero _ hc)
  unfold P
  rw [hi,mfderiv_id]
  rfl

end Orbit
end AncientKRF
