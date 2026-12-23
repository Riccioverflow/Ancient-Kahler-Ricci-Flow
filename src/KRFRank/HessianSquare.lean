import KRFRank.TurnDerivative
import KRFRank.ThirdDerivative
import KRFRank.RicciComponents
import DifferentialGeometry.Geometry.Operator.MetricTracePullback
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Drift

/-! # Square of the difference between Ricci and a Hermitian Hessian -/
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

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra

omit [BoundarylessManifold I M] [CompleteSpace E] [I.Boundaryless] in
theorem turn_pair (hk : IsKahler g J) (A B : TF 2) (x : M) :
    inner0S g x 2 (turnField hk A x) (turnField hk B x) = inner0S g x 2 (A x) (B x) :=
  inner0S_tensor0SPullbackCLE g g x x 2 (hk.linearEquiv x) (hk.orthogonal x) (A x) (B x)

theorem ricci_turn (hk : IsKahler g J) (A : TF 2) (x : M) :
    inner0S g x 2 (metricRicciAt g x) (turnField hk A x) =
      inner0S g x 2 (metricRicciAt g x) (A x) := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  let d := b.map (hk.linearEquiv x)
  have hd (i j) : g.inner x (d i) (d j) = if i = j then 1 else 0 :=
    (hk.orthogonal x _ _).trans (hb i j)
  conv_lhs => rw [orth_tensor02 (f := b) hb]
  conv_rhs => rw [orth_tensor02 (f := d) hd]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [turnField_two,metricRicciAt_apply_eq_ricciTensor,metricRicciAt_apply_eq_ricciTensor]
  exact congrArg (· * A x (vec2 (J x (b i)) (J x (b j)))) (hk.ricci_J x (b i) (b j)).symm

omit [BoundarylessManifold I M] in
theorem hess_trace (g : SmoothRiemannianMetric I M) (f : Fn) (x : M) :
    metricTracePair0SAt g (HessField g f x) = ΔG g f x :=
  (laplacian_eq_metricTrace_hessian (metricCov g) (metricCov_smooth g) g
    (leviCivitaConnection_isMetricCompatible g) f.contMDiff x).symm.trans
    (laplacian_levi_eq g f.contMDiff x)

def primitiveRic (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M) : Tensor0SSpace 2 I x :=
  (2 : ℝ) • metricRicciAt g x - (HessField g f x + turnField hk (HessField g f) x) -
    (c/2) • metricTensor0S g x

theorem primitiveRic_square (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (hd : Module.finrank ℝ E = 4) (hf : ΔG g f x = metricScalarAt g x - c) :
    normSq0S g x 2 (primitiveRic hk f c x) =
      4 * normSq0S g x 2 (metricRicciAt g x) - c^2 -
      8 * inner0S g x 2 (metricRicciAt g x) (HessField g f x) +
      2 * (inner0S g x 2 (HessField g f x) (HessField g f x) +
      inner0S g x 2 (turnField hk (HessField g f) x) (HessField g f x)) := by
  have ht : metricTracePair0SAt g (turnField hk (HessField g f) x) = ΔG g f x :=
    (metricTracePair0SAt_tensor0SPullbackCLE g g (hk.linearEquiv x)
      (hk.orthogonal x) (HessField g f x)).trans (hess_trace g f x)
  rw [primitiveRic,normSq0S_sub_smul_metricTensor0S,metricTracePair0SAt_sub,
    metricTracePair0SAt_smul,metricTracePair0SAt_add,ht,hess_trace,hf,hd]
  simp only [normSq0S,inner0S_sub_left,inner0S_sub_right,inner0S_add_left,inner0S_add_right,
    inner0S_smul_left,inner0S_smul_right,turn_pair,
    inner0S_symm g x (HessField g f x) (metricRicciAt g x),
    inner0S_symm g x (turnField hk (HessField g f) x) (metricRicciAt g x),
    inner0S_symm g x (HessField g f x) (turnField hk (HessField g f) x),ricci_turn,metricScalarAt]
  push_cast
  ring

end AncientKRF.TwoPlanes
end
