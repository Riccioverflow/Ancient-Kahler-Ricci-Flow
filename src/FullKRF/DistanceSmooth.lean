import FullKRF.DistanceCoordinate

/-! # Smoothness of a distance-preserving equivalence of compact manifolds -/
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
namespace DistanceCharts
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "Iₙ" => (𝓡 n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {H : SmoothRiemannianMetric (𝓡 n) N}
  [ConnectedSpace M] [ConnectedSpace N] [NeZero n]


theorem smooth (hH : RiemannianMetricComplete H) {e : M ≃ N}
    (h : ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y) :
    ContMDiff Iₙ Iₙ ∞ e := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  let : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace Iₙ N
  let := inducedMetricSpace G
  let := inducedMetricSpace H
  have he : Isometry e := h
  have he' : Isometry e.symm := by
    intro x y
    rw [← he.edist_eq,e.apply_symm_apply,e.apply_symm_apply]
  intro x
  obtain ⟨U,hU,hx,hs⟩ := Comparison.Distance.exists_open_contMDiff_riemannianEDistOf_sq G x
  have hn : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    he'.continuous.continuousAt.preimage_mem_nhds (by rw [e.symm_apply_apply]; exact hU.mem_nhds hx)
  obtain ⟨z,hz,hf⟩ := coordinates H hH (e x) hn
  let f (y : N) := fun i => sqDist H (z i) y
  have hg : ContMDiffAt Iₙ 𝓘(ℝ, Fin n → ℝ) ∞ (f ∘ e) x := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    have heq : (fun y => (f ∘ e) y i) = sqDist G (e.symm (z i)) := by
      funext y
      simp only [f,sqDist,Function.comp_apply,← h y (e.symm (z i)),e.apply_symm_apply]
    rw [heq]
    exact (hs.contMDiffAt ((hU.prod hU).mem_nhds ⟨hx,show e.symm (z i) ∈ U from hz i⟩)).comp x
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hl := hf.contMDiffOn_localInverse.contMDiffAt
    (hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source)
  apply (hl.comp x hg).congr_of_eventuallyEq
  filter_upwards [he.continuous.continuousAt.eventually hf.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

theorem diffeomorph_complete (hG : RiemannianMetricComplete G) (hH : RiemannianMetricComplete H)
    {e : M ≃ N}
    (h : ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y) :
    ∃ f : M ≃ₘ⟮Iₙ,Iₙ⟯ N, ⇑f = ⇑e := by
  have hi : ∀ x y, riemannianEDistOf G (e.symm x) (e.symm y) = riemannianEDistOf H x y := by
    intro x y
    rw [← h,e.apply_symm_apply,e.apply_symm_apply]
  exact ⟨⟨e,smooth hH h,smooth hG hi⟩,rfl⟩

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem diffeomorph [CompactSpace M] [CompactSpace N] {e : M ≃ N}
    (h : ∀ x y, riemannianEDistOf H (e x) (e y) = riemannianEDistOf G x y) :
    ∃ f : M ≃ₘ⟮Iₙ,Iₙ⟯ N, ⇑f = ⇑e :=
  diffeomorph_complete (.of_compact _) (.of_compact _) h

end DistanceCharts

end Paper
end AncientKRF
end
