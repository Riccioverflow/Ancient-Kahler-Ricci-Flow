import KRFSphere.Cotangent
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness

/-! # Exterior derivative of the metric dual of an arbitrary smooth one-form
The pairing argument follows DifferentialGeometry.Geometry.Connection.Hessian.Metric.
See NOTICE-DifferentialGeometry. -/
noncomputable section
open Bundle Set Filter FiberBundle Manifold
open scoped Topology Manifold ContDiff Bundle
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Coordinates.Frame
namespace AncientKRF.Sphere
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem dual_smooth (g : SmoothRiemannianMetric I M)
    {θ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x))) :
    ∃ X : ∀ x : M, TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) ∧
      ∀ x v, g.inner x (X x) v = θ x v := by
  let cv := fun x => (θ x).toLinearMap
  refine ⟨fun x => DifferentialGeometry.Geometry.Metric.metricSharp g x (cv x),
    metricSharp_contMDiff_total g (cv := cv) ?_,
    fun x v => DifferentialGeometry.Geometry.Metric.inner_metricSharp g x (cv x) v⟩
  intro a j
  have hB := chartBasisVec_contMDiffOn (I := I) a j
  rw [TangentBundle.trivializationAt_baseSet] at hB
  have he := ContMDiffOn.clm_bundle_apply (E₁ := TangentSpace I) (E₂ := fun _ : M => ℝ)
    (F₁ := E) (F₂ := ℝ) (b := id) (ϕ := θ)
    (v := chartBasisVecFiber (I := I) a j) hθ.contMDiffOn hB
  intro q hq
  exact (contMDiffWithinAt_totalSpace_iff.mp (he q hq)).2

theorem dual_derivative (g : SmoothRiemannianMetric I M)
    {θ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x)))
    {X : ∀ x : M, TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X))
    (he : ∀ x v, g.inner x (X x) v = θ x v) (x : M) (v w : TangentSpace I x) :
    (cotangentCov (leviCivitaConnection g)).toFun θ x v w =
      g.inner x ((leviCivitaConnection g).toFun X x v) w := by
  let W : ∀ y : M, TangentSpace I y := FiberBundle.extend E w
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
  have hWx : W x = w := by simp [W]
  have hθ' : MDiffAtCotangent θ x := (hθ x).mdifferentiableAt (by simp)
  have hh := cotangentCov_dualPairing (leviCivitaConnection g) hθ' hW v
  have hm : mvfderiv (I := I) (fun b => g.inner b (X b) (W b)) x v =
      g.inner x ((leviCivitaConnection g).toFun X x v) (W x) +
      g.inner x (X x) ((leviCivitaConnection g).toFun W x v) :=
    (leviCivitaConnection_isMetricCompatible g).apply
      ((hX x).mdifferentiableAt (by simp)) hW v
  rw [hWx] at hh hm
  rw [he x ((leviCivitaConnection g).toFun W x v),
    show (fun b => g.inner b (X b) (W b)) = (fun b => θ b (W b)) from funext fun b => he b _,
    hh] at hm
  exact add_right_cancel hm

theorem exterior_dual [I.Boundaryless] [T2Space M] [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    ∃ X : ∀ x : M, TangentSpace I x, ContMDiff I I.tangent ∞ (T% X) ∧
      ∀ x (v w : TangentSpace I x), exteriorDerivative α x ![v,w] =
        g.inner x ((leviCivitaConnection g).toFun X x v) w -
        g.inner x ((leviCivitaConnection g).toFun X x w) v := by
  obtain ⟨θ,hθ,rfl⟩ := one_form α
  obtain ⟨X,hX,he⟩ := dual_smooth g hθ
  refine ⟨X,hX,fun x v w => ?_⟩
  rw [exteriorDerivative_ofCotangent_apply (leviCivitaConnection g),
    dual_derivative g hθ hX he,dual_derivative g hθ hX he,
    leviCivitaConnection_torsion_eq_zero]
  simp

end AncientKRF.Sphere
end
