import KRFRank.TurnField
import DifferentialGeometry.Geometry.Operator.HessianDivergence

/-! # The covariant third derivative with the paper curvature convention -/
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

set_option maxHeartbeats 1000000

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
variable {s : ℕ}


abbrev HessField (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯) : TF 2 :=
  hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem third_symm (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯)
    (x : M) (u v w : TangentSpace I x) :
    metricNabla0S g (HessField g f) x (vec3 u v w) =
      metricNabla0S g (HessField g f) x (vec3 u w v) := by
  exact oneFormLastTwoSymmAt_of_leviCivita_du g f f.contMDiff
    (duSec f f.contMDiff) (HessField g f) (metricNabla0S g (HessField g f) x)
    (duSec_realizes f f.contMDiff)
    (nablaHess_realizes (metricCov g) (metricCov_smooth g) f f.contMDiff x) u v w

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem third_diff (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯)
    (x : M) (u v w : TangentSpace I x) :
    metricNabla0S g (HessField g f) x (vec3 u v w) -
      metricNabla0S g (HessField g f) x (vec3 v u w) =
        paperRm g x u v w (gradientFun g f x) := by
  let K := metricCurvatureSections g
  have h := oneFormThirdCovDerivCommAt_of_leviCivita_higherOrder g
    K.rm13 (duSec f f.contMDiff) (HessField g f) (differential1FormFun f x)
    (metricNabla0S g (HessField g f) x) K.rm13Realizes (duSec_apply f f.contMDiff x)
    (nablaHess_realizes (metricCov g) (metricCov_smooth g) f f.contMDiff x) u v w
  have hlow := rm04LowersRm13At_of_realizes g (metricCov g) K.rm13 K.rm04
    K.rm13Realizes K.rm04Realizes x u v w (gradientFun g f x)
  rw [differential1FormFun_eq_metric_dual_gradientFun g f x,← hlow] at h
  exact h

end AncientKRF.TwoPlanes
end
