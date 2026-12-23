import FullKRF.PointedBounds
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.ForwardTransfer
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Comparison maps on balls contained in the prescribed open sets -/
noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF
namespace Paper
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ D H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I' N}
  {J : TangentJ I M} {J' : TangentJ I' N} {x : M} {y : N} {ε : ℝ}

namespace PointedComparison
variable (C : PointedComparison g x h y ε) {r : ℝ}

theorem forward_ball (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : (Module.finrank ℝ E : ℝ) * ε ≤ 1/2) (hr : r ≤ ε⁻¹ - ε)
    (z : C.U) (hz : z.val ∈ riemannianBallOf g x r) :
    (C.φ z).val ∈ riemannianBallOf h y (2*r) := by
  let a : C.U := ⟨x,C.source_point⟩
  have hu : riemannianBallOf g a.val r ⊆ (C.U : Set M) :=
    fun _ hw => C.source_inner (lt_of_lt_of_le hw (ENNReal.ofReal_le_ofReal hr))
  have hm : z ∈ riemannianBallOf C.reference a r :=
    Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset g C.U a z hu hz
  have hb := Metric.riemannianBallOf_subset_of_inner_le_mul C.reference C.pulled a
    (r := r) (by norm_num : (0:ℝ) < 4) (fun w _ v => (C.bilipschitz he hε w v).1) hm
  change riemannianEDistOf C.pulled a z < ENNReal.ofReal (Real.sqrt 4 * r) at hb
  rw [pulled,riemannianEDistOf_pullbackMetricCross,show Real.sqrt 4 = 2 by norm_num] at hb
  have ht := (riemannianEDistOf_le_restrictOpen h C.V (C.φ a) (C.φ z)).trans_lt hb
  rw [show (C.φ a).val = y from C.pointed] at ht
  exact ht

theorem inverse_ball (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : (Module.finrank ℝ E : ℝ) * ε ≤ 1/2) (hr : r ≤ ε⁻¹ - ε)
    (z : C.V) (hz : z.val ∈ riemannianBallOf h y r) :
    (C.φ.symm z).val ∈ riemannianBallOf g x (2*r) := by
  let a : C.U := ⟨x,C.source_point⟩
  have ha : (C.φ a).val = y := C.pointed
  have hv : riemannianBallOf h (C.φ a).val r ⊆ (C.V : Set N) := by
    rw [ha]
    exact fun _ hw => C.target_inner (lt_of_lt_of_le hw (ENNReal.ofReal_le_ofReal hr))
  have hm : C.φ.symm z ∈ riemannianBallOf C.pulled a r := by
    change riemannianEDistOf C.pulled a (C.φ.symm z) < ENNReal.ofReal r
    rw [pulled,riemannianEDistOf_pullbackMetricCross,C.φ.apply_symm_apply]
    apply Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset h C.V _ _ hv
    rw [ha]
    exact hz
  have hb := Metric.riemannianBallOf_subset_of_inner_le_mul C.pulled C.reference a
    (r := r) (by norm_num : (0:ℝ) < 4) (fun w _ v => (C.bilipschitz he hε w v).2) hm
  rw [show Real.sqrt 4 = 2 by norm_num] at hb
  exact (riemannianEDistOf_le_restrictOpen g C.U a (C.φ.symm z)).trans_lt hb

end PointedComparison

end Paper
end AncientKRF
end
