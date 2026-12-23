import FullKRF.RealModuli
import KRFRank.CartanGlobal
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar

/-! # Global point symmetries from a constant-curvature tensor -/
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
open Symmetry DifferentialGeometry.Geometry.Connection.ParallelTransport
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [SigmaCompactSpace M] in
theorem parallel_radial_of_space_form {c : ℝ}
    (h : ∀ x (v w z : TangentSpace (𝓡 n) x),
      riemannOp (leviCivitaConnection G) x v w z =
        c • (G.inner x w z • v - G.inner x v z • w)) : ParallelRadial G := by
  intro γ hγ A B V hA hB hV ha hb hv t ht
  have h₁ := Construction.parallel_transport_preserves_inner_product G γ (N := 2) le_rfl
    hγ (lo := 0) (hi := 1) V V hV hV hv hv t ht
  have h₂ := Construction.parallel_transport_preserves_inner_product G γ (N := 2) le_rfl
    hγ (lo := 0) (hi := 1) B V hB hV hb hv t ht
  have h₃ := Construction.parallel_transport_preserves_inner_product G γ (N := 2) le_rfl
    hγ (lo := 0) (hi := 1) A B hA hB ha hb t ht
  have h₄ := Construction.parallel_transport_preserves_inner_product G γ (N := 2) le_rfl
    hγ (lo := 0) (hi := 1) A V hA hV ha hv t ht
  unfold Symmetry.radial
  rw [h,h]
  simp only [map_smul,map_sub,smul_eq_mul,h₁,h₂,h₃,h₄]

theorem symmetry_of_radial [NeZero n] [CompactSpace M] [SimplyConnectedSpace M]
    (hc : RiemannianMetricComplete G) (hp : ParallelRadial G) : GlobalSymmetry G := by
  let : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  intro x
  obtain ⟨he,hr⟩ := hp.local_reflections hc
  obtain ⟨s,hs⟩ := he.reflect (hr x)
  exact ⟨s,hs.fixed,hs.involutive,hs.neg,hs.iso⟩

theorem surface_symmetric [CompactSpace M] [SimplyConnectedSpace M]
    (hc : RiemannianMetricComplete G) (hn : n = 2) {c : ℝ} (hs : ∀ x, metricScalarAt G x = c) :
    GlobalSymmetry G := by
  let : NeZero n := ⟨by omega⟩
  apply symmetry_of_radial hc
  apply parallel_radial_of_space_form (c := c/2)
  intro x v w z
  rw [riemannOp_eq_scalar_div_two_of_finrank_eq_two G (by rw [finrank_euclideanSpace_fin]; exact hn),hs]

end Paper
end AncientKRF
end
