import FullKRF.RealReduction
import FullKRF.PicClassification

/-! # Noncompact classification through real dimension four and its weak PIC₁ variant -/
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
theorem theorem_1_2_noncompact_le_four [ConnectedSpace M] [NoncompactSpace M]
    (hp : WeakPIC2 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ)
    (hd : n ≤ 4) : Nonempty (RealFlowCover F) := by
  by_contra hf
  obtain ⟨d,hle,hc',P,hP⟩ := (realKappa_of_typeI hp hi hc).reduction hi hf
  have hdim := hP.dim
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace M)) (hc' (by omega))

theorem corollary_2_16_noncompact_le_four [ConnectedSpace M] [NoncompactSpace M]
    (hp : WeakPIC1 F) (hi : F.IsTypeI) (hc : F.Noncollapsed κ)
    (hd : n ≤ 4) : Nonempty (RealFlowCover F) :=
  theorem_1_2_noncompact_le_four hp.pic2 hi hc hd

theorem theorem_2_15_le_four [SimplyConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hd : n ≤ 4) :
    ∃ P : RealFlowCover F,
      ∃ e : (P.N.X × EuclideanSpace ℝ (Fin P.m)) ≃ₘ⟮(𝓡 P.k).prod (𝓡 P.m),𝓡 n⟯ M,
      ∀ t ≤ (0:ℝ), ∀ x v w, (pullbackMetricCross (F.S.metric t) e).inner x v w =
        P.N.g.inner x.1 v.1 w.1 - 2*t * ricciTensor P.N.g x.1 v.1 w.1 +
          (euclideanMetric (E := EuclideanSpace ℝ (Fin P.m))).inner x.2 v.2 w.2 := by
  obtain ⟨P⟩ := theorem_1_2_noncompact_le_four h.pic hi h.nc hd
  obtain ⟨e,_,he⟩ := P.trivial_cover
  exact ⟨P,e,he⟩

theorem corollary_2_16_alternative [ConnectedSpace M] (hp : WeakPIC1 F) (hi : F.IsTypeI)
    (hn : F.Noncollapsed κ) :
    Nonempty (RealFlowCover F) ∨
      ∃ d ≤ n, (d = n → CompactSpace M) ∧ ∃ P : RealLeaf.{u} d, P.Obstruction :=
  theorem_1_2_alternative hp.pic2 hi hn

end Paper
end AncientKRF
end
