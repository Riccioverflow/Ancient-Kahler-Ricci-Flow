import KRFRank.TurnTrace
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Drift

/-! # Divergence formulas for two Hessian pairings

The construction of the vector field generalizes the Ricci contraction from
DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Ricci/Drift.lean
(Apache-2.0, see LICENSE-DifferentialGeometry and NOTICE-DifferentialGeometry).
-/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


omit [BoundarylessManifold I M] in
theorem hessField_symm (g : SmoothRiemannianMetric I M) (f : Fn)
    (x : M) (u v : TangentSpace I x) :
    HessField g f x (vec2 u v) = HessField g f x (vec2 v u) := by
  rw [HessField,hessianSec_metricCov_eq_hessFun,hessianSec_metricCov_eq_hessFun,
    hessFun_symm_of_boundaryless g f.contMDiff]

variable [IsManifold I 1 M]

def tensorFlux (g : SmoothRiemannianMetric I M) (A : TF 2) (f : Fn) :
    SmoothField I M := by
  let α := Bochner.Tensor.Norm.partialEval0SField (s := 1) A (gradG g f)
  exact ⟨fun x => cotangentSharp g x (α x),
    cotangentSharp_gen_contMDiff_total g (fun a j =>
      cotangentSection_chartComponent_contMDiffOn α a j)⟩

omit [BoundarylessManifold I M] in
theorem tensorFlux_div (g : SmoothRiemannianMetric I M) (A : TF 2) (f : Fn)
    (ha : ∀ y : M, ∀ a b, A y (vec2 a b) = A y (vec2 b a)) (x : M) :
    divergenceG g (tensorFlux g A f) x =
      metricTraceFirstTwo0SAt g (metricNabla0S g A x) (fun _ : Fin 1 => gradientFun g f x) +
      inner0S g x 2 (A x) (HessField g f x) := by
  rw [← divergence_levi_eq]
  exact divergence_metricSharp_gradient_eq_inner_divergence_add_hessian g A ha f f.contMDiff x

omit [IsManifold I 1 M] in
theorem hessFlux_div (g : SmoothRiemannianMetric I M) (f : Fn) (x : M) :
    divergenceG g (tensorFlux g (HessField g f) f) x =
      mvfderiv (I := I) (ΔG g f) x (gradientFun g f x) +
      ricciTensor g x (gradientFun g f x) (gradientFun g f x) +
      inner0S g x 2 (HessField g f x) (HessField g f x) := by
  have he := hessian_divergence g f x (gradientFun g f x)
  have hL : laplacian (metricCov g) g f = ΔG g f :=
    funext (fun p => laplacian_levi_eq g f.contMDiff p)
  rw [hL,differential1FormFun_apply_eq_mvfderiv,metricRicciAt_apply_eq_ricciTensor] at he
  rw [tensorFlux_div g _ f (hessField_symm g f)]
  exact congrArg (· + inner0S g x 2 (HessField g f x) (HessField g f x)) he

omit [IsManifold I 1 M] in
theorem turnFlux_div (hk : IsKahler g J) (f : Fn) (x : M) :
    divergenceG g (tensorFlux g (turnField hk (HessField g f)) f) x =
      -ricciTensor g x (gradientFun g f x) (gradientFun g f x) +
      inner0S g x 2 (turnField hk (HessField g f) x) (HessField g f x) := by
  rw [tensorFlux_div,turn_hess_div]
  intro y a b
  rw [turnField_two,turnField_two,hessField_symm]

end AncientKRF.TwoPlanes
end
