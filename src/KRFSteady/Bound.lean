import KRFSteady.Slice
import KRFSteady.Pairing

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

namespace Harnack.Steady
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Calculus
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
open CovariantDerivative Realization
open scoped RealInnerProductSpace
open RankMP
open Minimum Ancient Strong
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
variable [SigmaCompactSpace M]

theorem local_bound (hp : Positive S) (h : EternalKappaSolution S J κ)
    (t : ℝ) (x : M) (W : VF I M) :
    ∃ a : ℝ, 0 < a ∧ ∀ (b : TF 1) (V : VF I M),
    ∀ᶠ y in 𝓝 x, a * (testFun (S.metric t) b V W y)^2 ≤
      2 * ricciTensor (S.metric t) y (up (S.metric t) b y - V y) (up (S.metric t) b y - V y) := by
  obtain ⟨Y,hY⟩ := solve hp h t W
  let g := S.metric t
  let f (y : M) := ricciTensor g y (Y y) (Y y)
  have hf : Continuous f := by
    have e : f = (fun y => metricRicci g y (fun _ => Y y)) := by
      funext y
      rw [metricRicci_apply]
      rw [show (fun _ : Fin 2 => Y y) = vec2 (Y y) (Y y) by funext i; fin_cases i <;> rfl]
      exact (metricRicciAt_apply_eq_ricciTensor g y (Y y) (Y y)).symm
    rw [e]
    exact (contMDiff_tensor0SField_apply (metricRicci g) (fun _ => Y)).continuous
  let C := f x + 1
  have nn (y : M) (v : TangentSpace I y) : 0 ≤ ricciTensor g y v v := by
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact ricci_nonneg (h.kahler t) y (h.bk t y) v
  have cp : 0 < C := add_pos_of_nonneg_of_pos (nn x _) one_pos
  refine ⟨C⁻¹,inv_pos.mpr cp,fun b V => ?_⟩
  filter_upwards [hf.continuousAt.eventually (gt_mem_nhds
    (show f x < C from lt_add_one _))] with y hy
  rw [test_ricci _ _ _ _ _ hY,inv_mul_le_iff₀ cp]
  let v := up g b y - V y
  have bnd : f y ≤ 2 * C := by
    have hle : f y < C := hy
    linarith
  refine ((h.kahler t).ricci_cauchy y (h.bk t y) (Y y) v).trans ?_
  refine (mul_le_mul_of_nonneg_right bnd (nn y v)).trans_eq ?_
  change 2 * C * ricciTensor g y v v = C * (2 * ricciTensor g y v v)
  ring

end Harnack.Steady
end AncientKRF
