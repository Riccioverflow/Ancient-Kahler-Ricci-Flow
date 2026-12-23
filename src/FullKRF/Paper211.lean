import FullKRF.RealSymmetric
import FullKRF.ParallelPast
import FullKRF.CoverCurvature

/-! # Lemma 2.11 with the product covering assumed only at time zero -/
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
variable [ConnectedSpace M]

theorem RealKappa.parallel_past (h : RealKappa F κ)
    (hz : ParallelCurvature (F.S.metric 0)) (ht : t ≤ 0) :
    ParallelCurvature (F.S.metric t) := by
  rcases ht.eq_or_lt with rfl|ht
  · exact hz
  by_cases hn : n = 0
  · let : Subsingleton (EuclideanSpace ℝ (Fin n)) := by subst n; infer_instance
    intro x
    apply ContinuousMultilinearMap.ext
    intro v
    exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 5) (Subsingleton.elim
      (α := EuclideanSpace ℝ (Fin n)) (v 0) 0)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact hn⟩
  intro x
  exact Frequency.parallel_past F h.pic.nonneg h.bounded hz ht x

/-- It suffices to assume local symmetry of the terminal metric. -/
theorem RealKappa.typeI_of_parallel (h : RealKappa F κ)
    (hz : ParallelCurvature (F.S.metric 0)) : F.IsTypeI :=
  h.typeI_of_scalar_constant fun _ ht => (h.parallel_past hz ht.le).scalar_constant

/-- Lemma 2.11. At the terminal slice the cover need not be finite.
The constant also bounds the fundamental groups in Lemma 2.4. -/
theorem lemma_2_11 (h : RealKappa F κ)
    (hc : Nonempty (SymmetricCover (F.S.metric 0))) (p : M) :
    Finite (FundamentalGroup M p) ∧
      (Nat.card (FundamentalGroup M p) : ℝ) ≤ commonBound n κ := by
  obtain ⟨P⟩ := hc
  exact h.typeI_order (h.typeI_of_parallel P.parallel) p

theorem SymmetricCover.terminal_deck_order (P : SymmetricCover (F.S.metric 0))
    (h : RealKappa F κ) :
    Finite (coveringDeckGroup P.projection) ∧
      (Nat.card (coveringDeckGroup P.projection) : ℝ) ≤ commonBound n κ :=
  P.deck_order h (h.typeI_of_parallel P.parallel)

end Paper
end AncientKRF
end
