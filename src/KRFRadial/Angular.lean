import KRFRadial.Metric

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
open Orbit
def dualForm (g : SmoothRiemannianMetric I M) (W : SmoothField I M) :
    DifferentialForm I M 1 :=
  DifferentialForm.ofCotangent (metricFlat g W)
    (ContMDiff.clm_bundle_apply (b := id) g.contMDiff W.contMDiff)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem dual_eval (g : SmoothRiemannianMetric I M) (W : SmoothField I M)
    (x : M) (u : TangentSpace I x) :
    dualForm g W x (fun _ => u) = g.inner x (W x) u := by
  rfl

omit [CompleteSpace E] [I.Boundaryless] in
theorem exterior_killing (hk : KillingField g X) (x : M) (u v : TangentSpace I x) :
    DifferentialForm.exteriorDerivative (dualForm g X) x ![u,v] =
      2 * g.inner x (metricCov g X x u) v := by
  unfold dualForm
  erw [DifferentialForm.exteriorDerivative_ofCotangent_apply (leviCivitaConnection g)]
  change (cotangentCov (leviCivitaConnection g)).toFun (metricFlat g X) x u v -
      (cotangentCov (leviCivitaConnection g)).toFun (metricFlat g X) x v u +
      metricFlat g X x ((leviCivitaConnection g).torsion x u v) = _
  rw [flat_deriv,flat_deriv,leviCivitaConnection_torsion_eq_zero]
  have k := hk x u v
  rw [g.symm x u] at k
  change g.inner x (metricCov g X x u) v + g.inner x (metricCov g X x v) u = 0 at k
  simp only [Pi.zero_apply,zero_apply,map_zero,add_zero]
  linarith

variable [SigmaCompactSpace M] {h : EternalKappaSolution S J κ}

theorem exterior_angular (d : Harnack.Steady.Reduction S h p) (x : M)
    (u v : TangentSpace I x) :
    DifferentialForm.exteriorDerivative (dualForm (S.metric 0) (angular d)) x ![u,v] ≤
      S.scalar 0 x * ((S.metric 0).inner x u u + (S.metric 0).inner x v v) := by
  let g := S.metric 0
  have k : KillingField g (angular d) := d.killing 0
  have e : metricCov g (angular d) x u = -J x (ricciSharp g x u) := angular_cov d x u
  change DifferentialForm.exteriorDerivative (dualForm g (angular d)) x ![u,v] ≤ _
  rw [exterior_killing k,e,map_neg,neg_apply,kahler_skew (h.kahler 0),neg_neg,inner_ricciSharp]
  have sc : S.scalar 0 x = metricScalarAt g x := by
    simp [g,metricScalarAt,SolutionFamily.scalar_apply,SolutionFamily.ricciAt]
  have nn := ricci_nonneg (h.kahler 0) x (h.bk 0 x) (u - J x v)
  simp only [metricRicciAt_apply_eq_ricciTensor,map_sub,sub_apply,
    ricciTensor_symm (S.metric 0) x (J x v) u,(h.kahler 0).ricci_J] at nn
  rw [sc,mul_add]
  linarith only [nn,ricci_diag (h.kahler 0) x (h.bk 0 x) u,ricci_diag (h.kahler 0) x (h.bk 0 x) v]

end Radial
end AncientKRF
