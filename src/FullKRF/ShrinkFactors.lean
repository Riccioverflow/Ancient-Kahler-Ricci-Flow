import FullKRF.ShrinkProduct
import FullKRF.ParallelShrink

/-! # Decomposition of a compact simply connected weakly PIC₂ shrinker -/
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

open Factor Symmetry
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
namespace CompactShrink
variable {l m : ℕ}

structure Split (C : CompactShrink.{u} n) (A : CompactShrink.{u} l) (B : CompactShrink.{u} m) where
  dim : l + m = n
  e : (A.X × B.X) ≃ₘ⟮(𝓡 l).prod (𝓡 m),𝓡 n⟯ C.X
  metric : pullbackMetricCross C.g e = A.g.prod B.g

theorem factors (C : CompactShrink.{u} n) (hs : ¬ NoCompactSplit C.g) :
    ∃ l m, 0 < l ∧ 0 < m ∧
      ∃ (A : CompactShrink.{u} l) (B : CompactShrink.{u} m), Nonempty (Split C A B) := by
  by_contra h
  apply hs
  intro l m hl hm N X _ _ _ _ _ _ _ _ _ _ _ _ g k e he
  have hd : l + m = n := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      (e.mfderivToContinuousLinearEquiv (by simp) (Classical.arbitrary (N × X))).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_prod,finrank_euclideanSpace_fin] using hdim
  obtain ⟨⟨_,hN⟩,⟨_,hX⟩⟩ := product_topology e.toHomeomorph
    (Classical.arbitrary N) (Classical.arbitrary X)
  let d := (Diffeomorph.prodComm (𝓡 m) (𝓡 l) X N ∞).trans e
  have hd' : pullbackMetricCross C.g d = k.prod g := by
    unfold d
    rw [← pullbackMetricCross_trans,he,swap_isometry]
  obtain ⟨⟨u,hu⟩,hp⟩ := C.left_data e he
  obtain ⟨⟨v,hv⟩,hq⟩ := C.left_data d hd'
  let A : CompactShrink.{u} l := {X := N,g := g,ψ := u,soliton := hu,pic := hp}
  let B : CompactShrink.{u} m := {X := X,g := k,ψ := v,soliton := hv,pic := hq}
  exact h ⟨l,m,NeZero.pos _,NeZero.pos _,A,B,⟨⟨hd,e,he⟩⟩⟩

theorem Split.symmetric {C : CompactShrink.{u} n} {A : CompactShrink.{u} l} {B : CompactShrink.{u} m}
    (D : Split C A B) (ha : GlobalSymmetry A.g) (hb : GlobalSymmetry B.g) :
    GlobalSymmetry C.g := by
  apply global_of_compact_parallel C.soliton.complete
  rw [parallel_iff]
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := D.e.surjective p
  refine (curvatureDerivativeNorm_pullbackMetricCross C.g D.e 1 (x,y)).symm.trans ?_
  rw [D.metric,norm_iff]
  apply ContinuousMultilinearMap.ext
  intro w
  have h₁ : curvCovDeriv A.g 1 x = 0 := ha.parallel x
  have h₂ : curvCovDeriv B.g 1 y = 0 := hb.parallel y
  rw [curvCovDeriv_prod_apply,h₁,h₂]
  exact add_zero _

end CompactShrink

end Paper
end AncientKRF
end
