import FullKRF.ProjectionSum
import FullKRF.PresentationPlacement

/-! # Metric splitting and smooth reconstruction with the flat coordinates -/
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

open CompactBlock Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
namespace KahlerPresentation
variable {m : ℕ} (P : KahlerPresentation F J m)
    (nc : F.Noncollapsed κ) (hs : ∀ x, F.S.scalar 0 x = 1)

def flat (x : M) : CSpace (m-P.k) := (P.e.symm x).2

theorem flat_smooth : ContMDiff (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) ∞ P.flat :=
  contMDiff_snd.comp P.e.symm.contMDiff

theorem compact_smooth :
    ContMDiff (𝓡 n) (𝓡 (P.block nc hs).d) ∞ (P.place nc hs).proj :=
  (P.place nc hs).smooth_proj

theorem metric_split (x : M) (v w : TangentSpace (𝓡 n) x) :
    (F.S.metric 0).inner x v w = (P.place nc hs).form x v w +
      euclideanMetric.inner (P.flat x)
        (mfderiv (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) P.flat x v)
        (mfderiv (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) P.flat x w) := by
  let I := (𝓡 (2*P.k)).prod 𝓘(ℝ,CSpace (m-P.k))
  have hg : pullbackMetricCross ((P.A.flow.S.metric 0).prod euclideanMetric) P.e.symm =
      F.S.metric 0 := by
    rw [← P.metric 0 le_rfl,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,
      pullbackMetricCross_refl]
  have h (u : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) I P.e.symm x u =
        (mfderiv (𝓡 n) (𝓡 (P.block nc hs).d) (P.place nc hs).proj x u,
          mfderiv (𝓡 n) 𝓘(ℝ,CSpace (m-P.k)) P.flat x u) :=
    DFunLike.congr_fun (mfderiv_prodMk ((P.compact_smooth nc hs).mdifferentiableAt (by simp))
      (P.flat_smooth.mdifferentiableAt (by simp))) u
  conv_lhs => rw [← hg]
  rw [pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner,h v,h w]
  rfl

theorem assemble {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Type u} [TopologicalSpace Y] [ChartedSpace E Y] {I : ModelWithCorners ℝ E E}
    {f : Y → M} {U : Set Y}
    (h : ContMDiffOn I (𝓡 (P.block nc hs).d) ∞ ((P.place nc hs).proj ∘ f) U)
    (he : ContMDiffOn I 𝓘(ℝ,CSpace (m-P.k)) ∞ (P.flat ∘ f) U) :
    ContMDiffOn I (𝓡 n) ∞ f U := by
  refine (P.e.contMDiff.comp_contMDiffOn (h.prodMk he)).congr ?_
  intro x _
  exact (P.e.apply_symm_apply _).symm

end KahlerPresentation

end Paper
end AncientKRF
end
