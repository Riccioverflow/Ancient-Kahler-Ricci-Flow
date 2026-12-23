import FullKRF.RealAssociated
import FullKRF.RealLimitTopology

/-! # Time-dependent conclusion of Lemma 2.9(ii) in dimensions ≤ 3 and the noncompact case in dimension 4 -/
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

/-- The full conclusion of 2.9(ii) with the time -1 normalization of Definition 2.5. -/
def ModuliLimit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] {B : Train F κ} (c : Seed B) : Prop :=
  let _ : ConnectedSpace (space c).M := c.targetConn
  CompleteLimit c ∧ SelfSimilarLimit (limit c) κ ∧
    InRealModuli ((limit c).metric (-1)) κ ∧
    ∀ a : ℝ, ∀ ha : 0 < a,
      InRealModuli (scaleMetric a⁻¹ (inv_pos.mpr ha) ((limit c).metric (-a))) κ

theorem lemma_2_9_ii_low (hd : n ≤ 3 ∨ (n ≤ 4 ∧ ¬ CompactSpace M))
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (p : M) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ (N : ℕ) (hp : ∀ i : ℕ, 0 < T (i+N))
      (hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop)
      (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M))
      (c : Seed (train h hi hp hu (fun _ => p))),
      ModuliLimit c := by
  obtain ⟨N,hp,hu,hnz,htan,c,hc,hs⟩ := lemma_2_9_ii_self_similar h hi hn p T ht
  let : ConnectedSpace (space c).M := c.targetConn
  have hall (g : SmoothRiemannianMetric (𝓡 n) (space c).M)
      (hg : LimitShrinker g κ) : InRealModuli g κ := by
    rcases hd with hd|⟨hd,hN⟩
    · exact hg.moduli_low hd
    have hnc : ¬ CompactSpace (space c).M := mt (compact_limit_iff c hn.two_le).mp hN
    obtain ⟨_,hf⟩ := hg.potential
    obtain ⟨Q,_,_⟩ := lemma_2_3_noncompact_le_four hf hg.pic hnc hd
    exact hg.moduli ⟨Q⟩
  change SelfSimilarLimit (limit c) κ at hs
  exact ⟨N,hp,hu,hnz,htan,c,hc,hs,hall _ hs.reference,fun a ha => hall _ (hs.slices a ha)⟩

end Paper
end AncientKRF
end
