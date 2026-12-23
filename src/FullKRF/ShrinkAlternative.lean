import FullKRF.ShrinkModuli
import FullKRF.ShrinkInduction

/-! # The unresolved compact factor, common to the shrinker and limit classifications -/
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

theorem LimitShrinker.alternative (h : LimitShrinker G κ) :
    InRealModuli G κ ∨
      ∃ d ≤ n, (¬ CompactSpace M → d < n) ∧
        ∃ C : CompactShrink.{u} d, C.Obstruction := by
  obtain ⟨_,hs⟩ := h.potential
  obtain ⟨P⟩ := hs.cover_splitting h.pic
  by_cases hg : GlobalSymmetry P.C.g
  · have he := P.C.einstein_of_constant hg.parallel.scalar_constant
    exact Or.inl (h.moduli ⟨P.toPresentation hg he⟩)
  obtain ⟨d,hd,hc⟩ := P.C.obstruction hg
  have he := P.dim
  exact Or.inr ⟨d,by omega,fun h => hd.trans_lt (P.k_lt h),hc⟩

theorem lemma_2_9_ii_alternative
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (p : M) (T : ℕ → ℝ) (ht : Tendsto T atTop atTop) :
    ∃ (N : ℕ) (hp : ∀ i : ℕ, 0 < T (i+N))
      (hu : Tendsto (fun i : ℕ => T (i+N)) atTop atTop)
      (_hn : NeZero n) (_htan : T2Space (TangentBundle (𝓡 n) M))
      (c : Seed (train h hi hp hu (fun _ => p))),
      CompleteLimit c ∧
      (let _ : ConnectedSpace (space c).M := c.targetConn
       SelfSimilarLimit (limit c) κ) ∧
      (ModuliLimit c ∨ ∃ d ≤ n, (¬ CompactSpace M → d < n) ∧
        ∃ C : CompactShrink.{u} d, C.Obstruction) := by
  obtain ⟨N,hp,hu,hnz,htan,c,hc,hs⟩ := lemma_2_9_ii_self_similar h hi hn p T ht
  let : ConnectedSpace (space c).M := c.targetConn
  change SelfSimilarLimit (limit c) κ at hs
  refine ⟨N,hp,hu,hnz,htan,c,hc,hs,?_⟩
  rcases hs.reference.alternative with hm | ⟨d,hd,hd',C,hC⟩
  · exact Or.inl ((moduliLimit_iff hc hs).mpr (hs.reference.moduli_iff.mp hm))
  exact Or.inr ⟨d,hd,fun hnc => hd' (mt (compact_limit_iff c hn.two_le).mp hnc),C,hC⟩

end Paper
end AncientKRF
end
