import FullKRF.RealExchangeLater
import FullKRF.SymmetricSplitting
import FullKRF.RealTensor

/-! # Point symmetries propagate from any past slice -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open Symmetry
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable [NeZero n]

theorem GlobalSymmetry.later [ConnectedSpace M] (h : GlobalSymmetry (F.S.metric s))
    (hb : F.UniformCurvature) (hs : s ≤ t) (ht : t ≤ 0) :
    GlobalSymmetry (F.S.metric t) := by
  rcases hs.eq_or_lt with rfl|hs
  · exact h
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  obtain ⟨B,_,hB⟩ := hb
  intro p
  obtain ⟨e,hp,he,hd,hg⟩ := h p
  refine ⟨e,hp,he,hd,?_⟩
  refine RicciFlow.pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
    F.S F.onPast (sub_lt_self s one_pos) hs (fun _ u => u.2.trans ht)
    (fun _ u => u.2.trans_le ht) (F.complete (s-1) (by linarith))
    (sq_nonneg B) ?_ e hg t ⟨hs.le,le_rfl⟩
  intro u hu x
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hB u (hu.2.trans ht) x) 2
  rwa [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at hh

theorem parallel_later [SimplyConnectedSpace M] [CompactSpace M]
    (hb : F.UniformCurvature) (hs : s ≤ t) (ht : t ≤ 0)
    (h : ParallelCurvature (F.S.metric s)) : ParallelCurvature (F.S.metric t) :=
  ((global_of_compact_parallel (F.complete _ (hs.trans ht)) h).later hb hs ht).parallel

end Paper
end AncientKRF
end
