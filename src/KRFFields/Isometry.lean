import KRFReduction.Lift
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.IsometryComplete

/-! # Forward preservation of every slice isometry on the eternal solution. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.TimeInterval

namespace AncientKRF
set_option maxHeartbeats 700000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}

theorem EternalKappaSolution.preserve_isometry (h : EternalKappaSolution S J κ)
    {a b : ℝ} (hab : a ≤ b) (f : M ≃ₘ⟮I, I⟯ M)
    (hf : pullbackMetricCross (S.metric a) f = S.metric a) :
    pullbackMetricCross (S.metric b) f = S.metric b := by
  rcases hab.eq_or_lt with rfl | lt
  · exact hf
  obtain ⟨C,_,hC⟩ := h.bounded
  refine RicciFlow.pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
    S h.solution (sub_lt_self a one_pos) lt (fun _ _ => Set.mem_univ _)
    (fun _ _ => Set.mem_univ _) (h.complete (a-1)) (sq_nonneg C)
    ?_ f hf b ⟨lt.le, le_rfl⟩
  intro t _ x
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hC t x) 2
  rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at q
  exact q

end AncientKRF
