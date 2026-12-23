import FullKRF.ShrinkFlowAlternative

/-! # The same compact exception in the model limit of Lemma 2.9(ii) -/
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

theorem lemma_2_9_ii_flow_alternative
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
        ∃ C : RealLeaf.{u} d, C.Obstruction) := by
  obtain ⟨N,hp,hu,hnz,htan,c,hc,hs,hh⟩ := lemma_2_9_ii_alternative h hi hn p T ht
  refine ⟨N,hp,hu,hnz,htan,c,hc,hs,?_⟩
  rcases hh with hm|⟨d,hd,hd',C,hC⟩
  · exact Or.inl hm
  exact Or.inr ⟨d,hd,hd',hC.ancient⟩

end Paper
end AncientKRF
end
