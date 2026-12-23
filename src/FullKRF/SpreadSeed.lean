import FullKRF.SpreadLipschitz
import FullKRF.SpreadPower

/-! # An initial plateau inside a ball with a scalar lower bound -/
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
  {g : SmoothRiemannianMetric I M}

namespace ScalarSpread
open RealPropagation
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

variable {q w P Z A c : ℝ} {N : ℕ}

variable [ConnectedSpace M]

omit [BoundarylessManifold I M] in
theorem initial (hi : F.IsTypeI) (hk : Cap F K) (hp : 0 ≤ P) :
    ∃ D > (0:ℝ), ∀ a < 0, ∀ x, 0 < F.S.scalar a x →
      (1-a)*F.S.scalar a x ≤ D ∧
      ∀ y, radius F.S x a y ≤ 2*((2*P+1)*width a (seed a (F.S.scalar a x) D) a) →
        F.S.scalar a x/2 ≤ F.S.scalar a y := by
  obtain ⟨L,hL,hg⟩ := lipschitz hi
  let D := K^2+4*(2*P+1)*L
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,fun a ha x hx => ⟨?_,?_⟩⟩
  · have h := hk a ha.le x
    rw [clock_sq ha.le,le_div_iff₀ (by linarith : 0 < 1-a),mul_comm] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · intro y hy
    exact small_ball ha.le hx hD hL (le_add_of_nonneg_left (sq_nonneg K)) hy (hg a ha x y)

end ScalarSpread
end AncientKRF
end
