import FullKRF.SplitProjections

/-! # Additive formula for the metric of projections at each split -/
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

open CompactBlock
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

namespace Placement
variable {A B C : CompactBlock.{u}} (P : Placement G J C) (s : Split C A B)
omit [SigmaCompactSpace M] [T2Space M]

def form (x : M) (v w : TangentSpace (𝓡 n) x) : ℝ :=
  C.g.inner (P.proj x) (mfderiv (𝓡 n) (𝓡 C.d) P.proj x v)
    (mfderiv (𝓡 n) (𝓡 C.d) P.proj x w)

theorem form_split (x : M) (v w : TangentSpace (𝓡 n) x) :
    P.form x v w = (P.left s).form x v w + (P.left s.swap).form x v w := by
  let I := (𝓡 A.d).prod (𝓡 B.d)
  have hg : pullbackMetricCross (A.g.prod B.g) s.e.symm = C.g := by
    have h : pullbackMetricCross C.g s.e = A.g.prod B.g := s.metric 0 le_rfl
    rw [← h,pullbackMetricCross_trans,Diffeomorph.symm_trans_self,pullbackMetricCross_refl]
  let f := (P.left s).proj
  let g := (P.left s.swap).proj
  have hf : MDifferentiableAt (𝓡 n) (𝓡 A.d) f x :=
    (P.left s).smooth_proj.mdifferentiableAt (by simp)
  have hq : MDifferentiableAt (𝓡 n) (𝓡 B.d) g x :=
    (P.left s.swap).smooth_proj.mdifferentiableAt (by simp)
  have h (u : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 C.d) I s.e.symm (P.proj x) (mfderiv (𝓡 n) (𝓡 C.d) P.proj x u) =
      (mfderiv (𝓡 n) (𝓡 A.d) f x u,mfderiv (𝓡 n) (𝓡 B.d) g x u) := by
    rw [← mfderiv_comp_apply x (s.e.symm.contMDiff.mdifferentiableAt (by simp))
      (P.smooth_proj.mdifferentiableAt (by simp))]
    exact DFunLike.congr_fun (mfderiv_prodMk hf hq) u
  unfold form
  rw [← hg,pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner]
  rw [h v,h w]
  rfl

end Placement

end Paper
end AncientKRF
end
