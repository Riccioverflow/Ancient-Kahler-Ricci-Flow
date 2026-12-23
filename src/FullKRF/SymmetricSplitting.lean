import FullKRF.RealRadial
import FullKRF.RealSplit
import FullKRF.SymmetricCover
import KRFRank.ParallelSymmetry

/-! # Symmetric times Euclidean splittings, including the zero-dimensional cases -/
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

open Symmetry DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

structure SymmetricSplitting (g : SmoothRiemannianMetric (𝓡 n) M) where
  k : ℕ
  m : ℕ
  dim : k + m = n
  C : SymmetricFactor.{u} k
  iso : (C.X × EuclideanSpace ℝ (Fin m)) ≃ₘ⟮(𝓡 k).prod (𝓡 m),𝓡 n⟯ M
  metric : pullbackMetricCross g iso = C.g.prod euclideanMetric

theorem global_of_compact_parallel [SimplyConnectedSpace M] [CompactSpace M]
    (hc : RiemannianMetricComplete G) (hs : ParallelCurvature G) : GlobalSymmetry G := by
  by_cases hn : n = 0
  · subst n
    intro p
    refine ⟨Diffeomorph.refl (𝓡 0) M ∞,rfl,fun _ => rfl,fun _ => ?_,?_⟩
    · exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
    · rw [pullbackMetricCross_refl]
  let : NeZero n := ⟨hn⟩
  exact symmetry_of_radial hc hs.radial

omit [SigmaCompactSpace M] in
theorem SymmetricSplitting.compact [SimplyConnectedSpace M] [CompactSpace M]
    (hs : GlobalSymmetry G) : Nonempty (SymmetricSplitting G) := by
  let C : SymmetricFactor.{u} n := {X := M, g := G, symm := hs}
  let p : (M × EuclideanSpace ℝ (Fin 0)) ≃ₘ⟮(𝓡 n).prod (𝓡 0),𝓡 n⟯ M :=
    { toFun := Prod.fst
      invFun := fun v => (v,0)
      left_inv := fun y => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_fst
      contMDiff_invFun := contMDiff_id.prodMk contMDiff_const }
  refine ⟨⟨n,0,rfl,C,p,?_⟩⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [SmoothRiemannianMetric.prod_inner,
    show v.2 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
    map_zero,zero_apply,add_zero]
  change G.inner x.1
      (mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) Prod.fst x v)
      (mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) Prod.fst x w) = _
  rw [mfderiv_fst]
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
theorem SymmetricSplitting.add_line {d : ℕ} {N : Type u} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [T2Space N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (S : SymmetricSplitting g) (hd : n = d + 1)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 d).prod 𝓘(ℝ,ℝ),𝓡 n⟯ M)
    (hg : pullbackMetricCross G e = g.prod euclideanMetric) :
    Nonempty (SymmetricSplitting G) := by
  obtain ⟨D,hi,_⟩ := join_E S.C.g S.m
  have hdim := S.dim
  refine ⟨⟨S.k,S.m+1,by omega,S.C,D.trans (Product.combine e S.iso),?_⟩⟩
  rw [← pullbackMetricCross_trans,Product.combine_iso e S.iso hg S.metric]
  exact hi

end Paper
end AncientKRF
end
