import FullKRF.Paper23
import FullKRF.RoundHolonomy

/-! # Global convergence of blow-downs on a compact simply connected manifold -/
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
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open RealBackward DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
open Isotropic.Deform

variable [SimplyConnectedSpace M] [CompactSpace M]
variable [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ}

theorem global_blowdown (c : Seed B) (hd : 2 ≤ n) :
    ∃ g : ℕ → SmoothRiemannianMetric (𝓡 n) (space c).M,
      (∀ k, MetricCPConvergenceOn univ k g (metric c 0) (metric c 0)) ∧
      ∀ᶠ i in atTop, ∃ e : (space c).M ≃ₘ⟮𝓡 n,𝓡 n⟯ M,
        g i = pullbackMetricCross
          (scaleMetric (B.T (index c i))⁻¹ (inv_pos.mpr (B.pos _))
            (F.S.metric (-B.T (index c i)))) e := by
  let : CompactSpace (space c).M := compact_moving_limit c hd
  obtain ⟨g,hg,hinner⟩ := diagonal_models c 0 zero_lt_one
  refine ⟨g,fun k => (hg univ isCompact_univ k).change_reference isCompact_univ _,?_⟩
  filter_upwards [hinner univ isCompact_univ,diffeo_of_compact_limit c inferInstance]
    with i hi hdif
  obtain ⟨e,he⟩ := hdif
  obtain ⟨U,_,hU,hg'⟩ := hi
  have hi0 : pullbackMetricCross ((B.term (index c i)).metric 0) e = g i := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,he]
    exact (hg' x (hU (mem_univ x)) v w).symm
  rw [Train.term,F.dilate_metric,zero_sub,mul_neg_one] at hi0
  exact ⟨e,hi0.symm⟩

theorem symmetric_blowdown (c : Seed B) (hd : 2 ≤ n) (h : ModuliLimit c) :
    SimplyConnectedSpace (space c).M ∧ GlobalSymmetry (metric c 0) ∧
    TwoPlanes.Einstein (metric c 0) (1/2) ∧
    ∀ x, metricScalarAt (metric c 0) x = (n:ℝ)/2 := by
  let : CompactSpace (space c).M := compact_moving_limit c hd
  obtain ⟨_,e,_⟩ := (diffeo_of_compact_limit c inferInstance).exists
  let : SimplyConnectedSpace (space c).M :=
    e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have hm : InRealModuli (metric c 0) κ := by
    have ht := h.2.2.1
    change InRealModuli (metric c (-1+1)) κ at ht
    rwa [neg_add_cancel] at ht
  obtain ⟨P⟩ := hm.quotient
  refine ⟨inferInstance,P.compact_factor.1,P.compact_factor.2,fun x => ?_⟩
  rw [P.scalar,P.compact_iso.1]


end Paper
end AncientKRF
end
