import KRFRank.Diameter
import KRFSphere.Shrinker
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction

/-! # Geometry and compactness of the marked shrinking limit -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


omit [IsManifold (𝓡 n) ∞ M] [SigmaCompactSpace M] in
theorem onto_compact {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [Nonempty N] [CompactSpace N]
    (D : PartialDiffeomorph (𝓡 n) (𝓡 n) N M ∞) (hd : univ ⊆ D.source) :
    ∃ e : N ≃ₘ⟮𝓡 n,𝓡 n⟯ M, ⇑e = ⇑D := by
  have he : D '' univ = D.target := by
    refine Subset.antisymm (image_subset_iff.mpr (fun x hx => D.map_source (hd hx))) ?_
    exact fun x hx => ⟨D.symm x,mem_univ _,D.right_inv hx⟩
  have hc := isCompact_univ.image_of_continuousOn (D.contMDiffOn.continuousOn.mono hd)
  have ho : IsOpen (D '' univ) := he.symm ▸ D.open_target
  have hu := IsClopen.eq_univ ⟨hc.isClosed,ho⟩ (univ_nonempty.image D)
  have ht : univ ⊆ D.target := (he.symm.trans hu).symm.subset
  exact ⟨{ toFun := D, invFun := D.symm
           left_inv := fun x => D.left_inv (hd (mem_univ x))
           right_inv := fun x => D.right_inv (ht (mem_univ x))
           contMDiff_toFun := contMDiffOn_univ.mp (D.contMDiffOn.mono hd)
           contMDiff_invFun := contMDiffOn_univ.mp (D.symm.contMDiffOn.mono ht) }, rfl⟩

/-- Common subsequence for the complex structures, rescaled metrics and reduced
lengths. When the limit is compact these comparisons are globally invertible. -/
structure Blowdown (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M) (κ : ℝ) (p : M)
    {T : ℕ → ℝ} (ht : ∀ i, 0 < T i)
    (P : PointedRiemannianManifold.{u} (𝓡 n)) (B : TangentJ (𝓡 n) P.M)
    (u : C^∞⟮𝓡 n, P.M; ℝ⟯) (V : ℕ → TangentJ (𝓡 n) P.M) : Prop where
  shrinker : Sphere.Shrinker P B u
  ancient : ∃ G : AncientFlow (𝓡 n) P.M, G.S.metric 0 = P.metric ∧ G.KappaSolution B κ
  smooth : Parallel.SmoothCharts V B
  compact : CompactSpace P.M ↔ CompactSpace M
  normalized : hamiltonNormalized P.metric u 1
  mass : normalizedShrinkerMass P.metric u = asymptoticReducedVolume F.S 0 p
  comparisons :
    ∃ (σ : ℕ → ℕ) (G : ℕ → SmoothRiemannianMetric (𝓡 n) P.M)
      (D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) P.M M ∞),
      StrictMono σ ∧ MetricCInfConvergenceOnCompacts G P.metric P.metric ∧
      (∀ i, D i P.basepoint = p) ∧
      ∀ K : Set P.M, IsCompact K →
        TendstoUniformlyOn (fun i x => redLength F.S 0 p (D i x) (T (σ i))) (⇑u) atTop K ∧
        ∀ᶠ i in atTop, K ⊆ (D i).source ∧ ∀ x ∈ K,
          (∀ v, mfderiv (𝓡 n) (𝓡 n) (D i) x (V i x v) =
            J (D i x) (mfderiv (𝓡 n) (𝓡 n) (D i) x v)) ∧
          ∀ v w, (G i).inner x v w = ((F.dilate (ht (σ i))).metric 0).inner (D i x)
            (mfderiv (𝓡 n) (𝓡 n) (D i) x v) (mfderiv (𝓡 n) (𝓡 n) (D i) x w)

end Backward
end AncientKRF
end
