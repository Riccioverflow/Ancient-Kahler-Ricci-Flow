import FullKRF.GaussianCover
import FullKRF.CompactPresentation
import FullKRF.RealRadial
import FullKRF.RealRicci
import DifferentialGeometry.Geometry.Metric.RicciSoliton.SurfaceShrinker

/-! # Lemma 2.3 in dimensions zero, one and two -/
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
open Factor DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
variable [ConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem lemma_2_3_surface (h : RicciShrinker G f) (hd : n = 2)
    (hnf : ∃ x, metricScalarAt G x ≠ 0) :
    ∃ P : RealPresentation G, P.k = n := by
  let : NeZero n := ⟨by omega⟩
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 := by
    rw [finrank_euclideanSpace_fin,hd]
  obtain ⟨p,hp⟩ := hnf
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : Finite (FundamentalGroup M (default : M)) := h.finite_fundamentalGroup p
  have hH := h.lift
  have hnf' : ∃ x, metricScalarAt (liftedMetric G) x ≠ 0 := by
    refine ⟨basePoint,?_⟩
    rw [metricScalarAt_lifted]
    exact hp
  obtain ⟨hc,hs⟩ :=
    Metric.RicciSoliton.complete_surface_shrinker_compact_constant_scalar _ _ zero_lt_one hd'
      hH.complete hH.equation hnf'
  apply presentation_of_compact_cover (surface_symmetric hH.complete hd hs)
  intro x u v
  rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two _ hd',hs]

/-- No curvature sign or noncollapsing hypothesis is required in dimensions at most two. -/
theorem lemma_2_3_low (h : RicciShrinker G f) (hd : n ≤ 2) : Nonempty (RealPresentation G) := by
  by_cases hn : ∃ x, metricScalarAt G x ≠ 0
  · have hge : 2 ≤ n := by
      obtain ⟨x,hx⟩ := hn
      by_contra! he
      exact hx (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _
        (metricRm04At_eq_zero_of_finrank_le_one G (by rw [finrank_euclideanSpace_fin]; omega) x))
    exact ⟨(lemma_2_3_surface h (le_antisymm hd hge) hn).choose⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  exact ⟨(lemma_2_3_gaussian h (show metricScalarAt G x = 0 from
    Classical.byContradiction fun hx => hn ⟨x,hx⟩)).choose⟩

end Paper
end AncientKRF
end
