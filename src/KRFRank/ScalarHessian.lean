import KRFRank.RicciTraceFrame
import KRFRank.NormalSlots

/-! # Hessian of a scalar curvature function with vanishing gradient -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I


omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem hess_zero (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hz : ∀ y : M, ∀ w, mvfderiv (I := I) f y w = 0)
    (x : M) (a : TangentSpace I x) :
    hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 a a) = 0 := by
  obtain ⟨V,hv,hV⟩ := exists_section_with_value_and_covariantDerivative_zero (metricCov g) x a
  have h := normal_derivative g (duSec f hf) (fun _ => V) V x (fun _ => hV)
  have h₁ : (fun y => duSec f hf y (fun _ => V y)) = fun _ : M => (0:ℝ) := by
    funext y
    rw [duSec_apply,differential1FormFun_apply_eq_mvfderiv,hz]
  have h₂ : Fin.cons (V x) (fun _ : Fin 1 => V x) = vec2 (I := I) a a := by
    rw [hv]
    funext i; fin_cases i <;> rfl
  rw [h₁,mvfderiv_const,zero_apply,h₂] at h
  exact h.symm

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem scalar_hess_zero (hz : ∀ y, gradientFun g (metricScalarAt g) y = 0)
    (x : M) (z : TangentSpace I x) : hessianScalar g x (vec2 z z) = 0 := by
  rw [hessianScalar_apply_def]
  apply hess_zero
  intro y w
  change mvfderiv (I := I) (metricScalarAt g) y w = 0
  rw [← inner_gradientFun,hz,map_zero]
  rfl

end AncientKRF.TwoPlanes
end
