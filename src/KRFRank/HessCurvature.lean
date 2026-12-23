import KRFRank.PrimitiveField

/-! # Third derivatives of a Kähler soliton potential from curvature -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open KahlerIdentities TwoPlanes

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



variable {f : C^∞⟮I,M;ℝ⟯}

omit [BoundarylessManifold I M] in
theorem turn_hessian (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) :
    turnField hk (HessField g f) = HessField g f := by
  ext x : 1
  apply tensor0SSpace_ext 2 x
  intro z
  have hz : z = vec2 (I := I) (z 0) (z 1) := by funext i; fin_cases i <;> rfl
  rw [hz,turnField_two]
  simp only [HessField,hessianSec_metricCov_eq_hessFun]
  have h := hs x (J x (z 0)) (J x (z 1))
  rw [hk.ricci_J,hk.orthogonal] at h
  linarith only [h,hs x (z 0) (z 1)]

omit [BoundarylessManifold I M] in
theorem hess_curvature (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (x : M) (a u : TangentSpace I x) :
    metricNabla0S g (HessField g f) x (vec3 a u u) =
      -(metricRm04 g x (vec4 u a (gradientFun g f x) u) +
        metricRm04 g x (vec4 (J x u) a (gradientFun g f x) (J x u))) := by
  have he (a v w : TangentSpace I x) :=
    turnField_d1_two hk (HessField g f) x a v w
  simp only [turn_hessian hk hs] at he
  have hc := third_closed hk f x a u
  have h := third_line hk f x u a
  dsimp only at hc h
  rw [turn_hessian hk hs] at h
  have ht := he (J x u) (J x u) a
  rw [hk.square,three_neg_mid] at ht
  rw [← he a u u,← he u u a,← neg_eq_iff_eq_neg.mpr ht] at hc
  linarith only [hc,h]

end AncientKRF.Soliton
end
