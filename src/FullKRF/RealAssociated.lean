import FullKRF.RealTimeIsometry
import FullKRF.RealLowLimit
import FullKRF.RealFour

/-! # Self-similar limit on the whole negative time axis and finite product cover -/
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
open RealBackward
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


variable [ConnectedSpace M]

/-- A flow defined at all negative times. Every interval is canonical
from its initial slice and the normalized metrics are all isometric. -/
structure SelfSimilarLimit (S : SolutionFamily (I := 𝓡 n) (M := M)) (κ : ℝ)
    [T2Space (TangentBundle (𝓡 n) M)] : Prop where
  canonical : CanonicalShrinking S
  reference : LimitShrinker (S.metric (-1)) κ
  slices : ∀ a : ℝ, ∀ ha : 0 < a, LimitShrinker
    (scaleMetric a⁻¹ (inv_pos.mpr ha) (S.metric (-a))) κ
  isometric : ∀ a : ℝ, ∀ ha : 0 < a, ∃ e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M,
    pullbackMetricCross (S.metric (-1)) e = scaleMetric a⁻¹ (inv_pos.mpr ha) (S.metric (-a))
  splitting : ∃ f, RicciShrinker (S.metric (-1)) f ∧ Nonempty (ShrinkCover (S.metric (-1)) f)

theorem lemma_2_9_ii_self_similar
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (p : M) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ (N : ℕ) (hp : ∀ i : ℕ, 0 < T (i+N))
      (hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop)
      (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M))
      (c : Seed (train h hi hp hu (fun _ => p))),
      CompleteLimit c ∧
      (let _ : ConnectedSpace (space c).M := c.targetConn
       SelfSimilarLimit (limit c) κ) := by
  obtain ⟨N,hp,hu,hnz,htan,c,hc,hs⟩ := lemma_2_9_ii_slices h hi hn p T ht
  refine ⟨N,hp,hu,hnz,htan,c,hc,?_⟩
  let : ConnectedSpace (space c).M := c.targetConn
  have h1 : LimitShrinker ((limit c).metric (-1)) κ := by
    simpa only [inv_one,scaleMetric_one_eq] using hs 1 zero_lt_one
  have hcan : CanonicalShrinking (limit c) := canonical_shrinking hc.solution hc.complete
    (train h hi hp hu (fun _ => p)).cp hc.cap hs
  obtain ⟨f,hf⟩ := h1.potential
  exact ⟨hcan,h1,hs,fun a ha => hcan.at_one ha,f,hf,hf.cover_splitting h1.pic⟩

end Paper
end AncientKRF
end
