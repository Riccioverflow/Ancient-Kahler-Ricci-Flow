import FullKRF.ThreeSolution
import FullKRF.RealRound
import FullKRF.RealDescent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplitSurface

/-! # A fixed cylinder for each nonflat noncompact three-dimensional Type-I solution -/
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

open DifferentialGeometry.Topology.Covering DifferentialGeometry.Topology.Covering.UniversalCover
open Surface DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace DimensionThree

variable [ConnectedSpace M] [NoncompactSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

theorem cylinder (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F) (hd : n = 3) :
    ∃ (T : ℝ) (hT : 0 < T), ∃ e : (UnitSphere 2 × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ,ℝ),𝓡 n⟯ UniversalCover M,
      ∀ t : ℝ, ∀ ht : t ≤ 0, pullbackMetricCross (liftedMetric (F.S.metric t)) e =
        (scaleMetric (2 * (T - t)) (mul_pos (by norm_num) (sub_pos.mpr (ht.trans_lt hT)))
          (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod euclideanMetric := by
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 3 := by
    rw [finrank_euclideanSpace_fin,hd]
  have hs := real_solution h hd hn (default : M)
  obtain ⟨x,v,w,hvw,h0⟩ := h.null_plane hi hn (t := 0) le_rfl
  obtain ⟨T,hT,e,he⟩ := ancientKappa_null_plane_fixed_round_cylinder
    (pointed F (default : M)) hs hd' 0 le_rfl x v w hvw h0
  refine ⟨T,hT,e,?_⟩
  intro t ht
  apply SmoothRiemannianMetric.ext_inner
  rintro ⟨x,s⟩ ⟨v,a⟩ ⟨w,b⟩
  rw [pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner,scaleMetric_inner,
    euclideanMetric_inner]
  change _ = _ + inner ℝ (a : ℝ) (b : ℝ)
  rw [Real.inner_apply]
  exact he t ht x s v w a b

end DimensionThree

end Paper
end AncientKRF
end
