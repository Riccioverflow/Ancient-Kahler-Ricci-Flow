import KRFRank.HodgeIndex
import KRFRank.RicciClosed
import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.MetricConnectionDifference

/-! # The trace-free representative of the Ricci form is closed -/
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


open MetricCompatibility.Tensor

def primitiveField (hk : IsKahler g J) (f : Fn) (c : ℝ) : TF 2 :=
  (2 : ℝ) • metricRicci g - (HessField g f + turnField hk (HessField g f)) -
    (c/2) • metricTensorField g

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem primitiveField_apply (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M) :
    primitiveField hk f c x = primitiveRic hk f c x := rfl

omit [BoundarylessManifold I M] in
theorem primitive_trace (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (hd : Module.finrank ℝ E = 4) (hf : ΔG g f x = metricScalarAt g x - c) :
    metricTracePair0SAt g (primitiveField hk f c x) = 0 := by
  have ht : metricTracePair0SAt g (turnField hk (HessField g f) x) = ΔG g f x :=
    (metricTracePair0SAt_tensor0SPullbackCLE g g (hk.linearEquiv x)
      (hk.orthogonal x) (HessField g f x)).trans (hess_trace g f x)
  rw [primitiveField_apply,primitiveRic,metricTracePair0SAt_sub,metricTracePair0SAt_sub,
    metricTracePair0SAt_smul,metricTracePair0SAt_add,ht,hess_trace,metricTracePair0SAt_smul,
    metricTracePair0SAt_metric,hd,← metricScalarAt_def,hf]
  push_cast
  ring

theorem primitive_symm (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (v w : TangentSpace I x) :
    primitiveField hk f c x (vec2 v w) = primitiveField hk f c x (vec2 w v) := by
  rw [primitiveField_apply,primitive_apply,primitive_apply,ricciTensor_symm g x v w,
    g.symm x v w,hessFun_symm_of_boundaryless g f.contMDiff x v w,
    hessFun_symm_of_boundaryless g f.contMDiff x (J x v) (J x w)]

theorem primitive_turn (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (v w : TangentSpace I x) :
    primitiveField hk f c x (vec2 (J x v) (J x w)) = primitiveField hk f c x (vec2 v w) := by
  rw [primitiveField_apply,primitive_apply,primitive_apply,hk.ricci_J,hk.orthogonal,
    hk.square,hk.square,map_neg,map_neg,
    show (-hessFun g f x v) w = -(hessFun g f x v w) from rfl,neg_neg,add_comm (hessFun _ _ _ _ _)]

omit [BoundarylessManifold I M] in
theorem third_closed (hk : IsKahler g J) (f : Fn) (x : M) (a u : TangentSpace I x) :
    let D := metricNabla0S g (HessField g f) x
    D (vec3 a u u) + D (vec3 a (J x u) (J x u)) =
      (D (vec3 u u a) + D (vec3 u (J x u) (J x a))) +
      (D (vec3 (J x u) (J x u) a) - D (vec3 (J x u) u (J x a))) := by
  have k := hk.identities x
  have hc := k.cyclic u (J x u) (J x a) (gradientFun g f x)
  rw [k.invariant,k.skew u a,k.moveJ a u] at hc
  dsimp only
  rw [third_symm g f x u u a,third_symm g f x (J x u) (J x u) a]
  linarith only [hc,third_diff g f x a u u,third_diff g f x a (J x u) (J x u),
    third_diff g f x u (J x u) (J x a)]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem primitive_d1 (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (a u v : TangentSpace I x) :
    metricNabla0S g (primitiveField hk f c) x (vec3 a u v) =
      2 * dRic g x a u v - (metricNabla0S g (HessField g f) x (vec3 a u v) +
        metricNabla0S g (HessField g f) x (vec3 a (J x u) (J x v))) := by
  rw [primitiveField,metricNabla0S_sub,metricNabla0S_sub,metricNabla0S_smul,metricNabla0S_add,
    metricNabla0S_smul,metricNabla0S_self,smul_zero,sub_zero,← turnField_d1_two hk]
  rfl

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem primitive_closed (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (f : Fn) (c : ℝ) (x : M) (a u : TangentSpace I x) :
    let D := metricNabla0S g (primitiveField hk f c) x
    D (vec3 a u u) = D (vec3 u u a) + D (vec3 (J x u) (J x u) a) := by
  dsimp only
  rw [primitive_d1,primitive_d1,primitive_d1,hk.square,three_neg_mid,
    dRic_closed hk hc x a u]
  linarith only [third_closed hk f x a u]

end AncientKRF.TwoPlanes
end
