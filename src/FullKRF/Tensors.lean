import FullKRF.Smooth
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Evaluation

/-! # Convergence of the forms, scalar curvature and full curvature tensor -/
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

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
namespace Extract
variable (c : Extract B)

theorem sources {K : Set c.P.M} (hK : IsCompact K) :
    ∀ᶠ i in atTop, K ⊆ (c.chart i).source := by
  obtain ⟨N,hN⟩ := c.maps.source_subset hK
  exact c.strict.tendsto_atTop.eventually (eventually_atTop.mpr ⟨N,hN⟩)

theorem metrics (ht : t ≤ 0) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      MetricCInfConvergenceOnCompacts G (c.S.metric t) (c.S.metric t) ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop, ∃ U : Opens c.P.M, K ⊆ U ∧
        (U : Set c.P.M) ⊆ (c.chart i).source ∧
        ∀ x ∈ U, ∀ v w, (G i).inner x v w = c.pulled t i x v w := by
  obtain ⟨G,hG,hp⟩ := c.smooth_slice ht
  refine ⟨G,hG,fun K hK => ?_⟩
  filter_upwards [hp K hK,c.sources hK] with i hi hs
  obtain ⟨U,hU,hKU,he⟩ := hi
  exact ⟨⟨U ∩ (c.chart i).source,hU.inter (c.chart i).open_source⟩,
    Set.subset_inter hKU hs,inter_subset_right,fun x hx => he x hx.1⟩

theorem pull_converges (ht : t ≤ 0) (x : c.P.M) (u v : TangentSpace (𝓡 n) x) :
    Tendsto (fun i => c.pulled t i x u v) atTop (𝓝 ((c.S.metric t).inner x u v)) := by
  obtain ⟨G,hG,hp⟩ := c.metrics ht
  refine ((hG {x} isCompact_singleton 0).tendsto_inner isCompact_singleton
    (mem_singleton x) u v).congr' ?_
  filter_upwards [hp {x} isCompact_singleton] with i hi
  obtain ⟨U,hU,_,he⟩ := hi
  exact he x (hU (mem_singleton x)) u v

theorem scalar_converges (ht : t ≤ 0) (x : c.P.M) :
    Tendsto (fun i => (B.flow (c.index i)).S.scalar t (c.map i x))
      atTop (𝓝 (c.S.scalar t x)) := by
  obtain ⟨G,hG,hp⟩ := c.metrics ht
  have h := (hG {x} isCompact_singleton 2).tendstoUniformlyOn_metricScalarAt isCompact_singleton
  refine (h.tendsto_at (mem_singleton x)).congr' ?_
  filter_upwards [hp {x} isCompact_singleton] with i hi
  obtain ⟨U,hU,hs,he⟩ := hi
  exact metricScalarAt_eq_of_partialDiffeomorph_inner (G i)
    ((B.flow (c.index i)).S.metric t) (c.chart i) U hs he (hU (mem_singleton x))

theorem normalized : c.S.scalar (-depth n) c.P.basepoint = 1 := by
  have h := c.scalar_converges (neg_nonpos.mpr (depth_pos n).le) c.P.basepoint
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall (fun i => by
    simp only [c.center,B.unit])))

theorem tensor_limit (ht : t ≤ 0) (x : c.P.M) (v w z u : TangentSpace (𝓡 n) x) :
    Tendsto (fun i =>
      let D := mfderiv (𝓡 n) (𝓡 n) (c.map i) x
      paperRm ((B.flow (c.index i)).S.metric t) (c.map i x) (D v) (D w) (D z) (D u))
      atTop (𝓝 (paperRm (c.S.metric t) x v w z u)) := by
  obtain ⟨G,hG,hp⟩ := c.metrics ht
  have hc := (hG {x} isCompact_singleton 2).tendsto_metricRm04StandardAt
    isCompact_singleton (mem_singleton x) v w z u
  refine hc.neg.congr' ?_
  filter_upwards [hp {x} isCompact_singleton] with i hi
  obtain ⟨U,hU,hs,he⟩ := hi
  exact congrArg Neg.neg (tensor_local_pullback (G i) ((B.flow (c.index i)).S.metric t)
    (c.chart i) U hs he ⟨x,hU (mem_singleton x)⟩ v w z u)

end Extract

end Paper
end AncientKRF
end
