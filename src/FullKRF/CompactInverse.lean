import FullKRF.FiberInverse
import DifferentialGeometry.Topology.Covering.SimplyConnectedCover

/-! # A lower differential bound between compact factors of equal dimension gives a diffeomorphism -/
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

open DifferentialGeometry.Topology.Manifold
omit [SigmaCompactSpace M]
variable {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SimplyConnectedSpace N]
    [CompactSpace M] [ConnectedSpace M]

theorem diffeomorph_of_lower (G : SmoothRiemannianMetric (𝓡 n) M)
    (H : SmoothRiemannianMetric (𝓡 d) N) {f : M → N}
    (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) (hd : n = d)
    {c : ℝ} (hc : 0 < c) (hl : ∀ x v, c * G.inner x v v ≤
      H.inner (f x) (mfderiv (𝓡 n) (𝓡 d) f x v) (mfderiv (𝓡 n) (𝓡 d) f x v)) :
    ∃ e : M ≃ₘ⟮𝓡 n,𝓡 d⟯ N, ⇑e = f := by
  have h : IsLocalDiffeomorph (𝓡 n) (𝓡 d) ∞ f := by
    intro x
    apply isLocalDiffeomorphAt_of_injective_mfderiv hf.contMDiffOn isOpen_univ (mem_univ _)
      (by rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin,hd])
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra hn
    have he := hl x v
    rw [hv,map_zero] at he
    exact (not_lt_of_ge he) (mul_pos hc (G.pos _ _ hn))
  have hcov := isLocalHomeomorph_iff_isCoveringMap.mp h.isLocalHomeomorph
  let : LocallyPathConnectedSpace N := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) N
  exact ⟨h.diffeomorphOfBijective hcov.bijective_of_simplyConnected,rfl⟩

end Paper
end AncientKRF
end
