import KRFRank.HessianSquare
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm

/-! # The Kähler Ricci potential as a tensor equation -/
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


def RicciPotential (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (f : Fn) (c : ℝ) : Prop :=
  ∀ x : M, ∀ v w : TangentSpace I x, 2 * ricciTensor g x v w =
    c/2 * g.inner x v w + hessFun g f x v w + hessFun g f x (J x v) (J x w)

theorem primitive_apply (hk : IsKahler g J) (f : Fn) (c : ℝ)
    (x : M) (v w : TangentSpace I x) :
    primitiveRic hk f c x (vec2 v w) =
      2 * ricciTensor g x v w - (hessFun g f x v w + hessFun g f x (J x v) (J x w)) -
      c/2 * g.inner x v w := by
  simp only [primitiveRic,Tensor0SSpace.sub_apply,add_apply,Tensor0SSpace.smul_apply,
    smul_eq_mul,metricRicciAt_apply_eq_ricciTensor,metricTensor0S_apply,turnField_two,
    HessField,hessianSec_metricCov_eq_hessFun]
  rfl

theorem primitive_zero_iff (hk : IsKahler g J) (f : Fn) (c : ℝ) :
    (∀ x, primitiveRic hk f c x = 0) ↔ RicciPotential g J f c := by
  constructor
  · intro he x v w
    have hp := primitive_apply hk f c x v w
    rw [he,zero_apply] at hp
    linarith only [hp]
  intro hh x
  apply tensor0SSpace_ext 2 x
  intro z
  have hz : z = vec2 (I := I) (z 0) (z 1) := by funext i; fin_cases i <;> rfl
  rw [hz,primitive_apply,hh,zero_apply]
  ring

theorem RicciPotential.trace (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    {f : Fn} {c : ℝ} (he : RicciPotential g J f c) (x : M) :
    ΔG g f x = metricScalarAt g x - c := by
  have hz := (primitive_zero_iff hk f c).mpr he x
  rw [primitiveRic,sub_eq_zero] at hz
  have h := congrArg (metricTracePair0SAt g) hz
  have ht : metricTracePair0SAt g (turnField hk (HessField g f) x) = ΔG g f x :=
    (metricTracePair0SAt_tensor0SPullbackCLE g g (hk.linearEquiv x)
      (hk.orthogonal x) (HessField g f x)).trans (hess_trace g f x)
  rw [metricTracePair0SAt_sub,metricTracePair0SAt_smul,metricTracePair0SAt_add,ht,hess_trace,
    metricTracePair0SAt_smul,metricTracePair0SAt_metric,hd,← metricScalarAt_def] at h
  push_cast at h
  linarith only [h]

end AncientKRF.TwoPlanes
end
