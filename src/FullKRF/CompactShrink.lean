import FullKRF.RealLine

/-! # The compact simply connected shrinking factor before symmetry classification -/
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
structure CompactShrink (k : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
  [manifold : IsManifold (𝓡 k) ∞ X]
  [separated : T2Space X]
  [compact : CompactSpace X]
  [simply : SimplyConnectedSpace X]
  g : SmoothRiemannianMetric (𝓡 k) X
  ψ : C^∞⟮𝓡 k,X;ℝ⟯
  soliton : RicciShrinker g ψ
  pic : ∀ x, PIC2 (paperRm g x)

attribute [instance] CompactShrink.top CompactShrink.charts CompactShrink.manifold
  CompactShrink.separated CompactShrink.compact CompactShrink.simply

theorem CompactShrink.positive {k : ℕ} (C : CompactShrink.{u} k)
    (x : C.X) (v : TangentSpace (𝓡 k) x) (hv : v ≠ 0) : 0 < ricciTensor C.g x v v :=
  C.soliton.pos_of_compact C.pic x v hv

structure ShrinkSplitting (g : SmoothRiemannianMetric (𝓡 n) M) (f : C^∞⟮𝓡 n,M;ℝ⟯) where
  k : ℕ
  m : ℕ
  dim : k + m = n
  C : CompactShrink.{u} k
  iso : (C.X × EuclideanSpace ℝ (Fin m)) ≃ₘ⟮(𝓡 k).prod (𝓡 m),𝓡 n⟯ M
  metric : pullbackMetricCross g iso = C.g.prod euclideanMetric
  potential : ∀ p, f (iso p) = C.ψ p.1 + ‖p.2‖ ^ 2 / 4

variable [SimplyConnectedSpace M] {f : C^∞⟮𝓡 n,M;ℝ⟯}

theorem RicciShrinker.zero_factor [CompactSpace M]
    (h : RicciShrinker G f) (hp : ∀ x, PIC2 (paperRm G x)) :
    Nonempty (ShrinkSplitting G f) := by
  let C : CompactShrink.{u} n := {X := M, g := G, ψ := f, soliton := h, pic := hp}
  let p : (M × EuclideanSpace ℝ (Fin 0)) ≃ₘ⟮(𝓡 n).prod (𝓡 0),𝓡 n⟯ M :=
    { toFun := Prod.fst
      invFun := fun v => (v,0)
      left_inv := fun y => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_fst
      contMDiff_invFun := contMDiff_id.prodMk contMDiff_const }
  refine ⟨⟨n,0,rfl,C,p,?_,?_⟩⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [SmoothRiemannianMetric.prod_inner,
      show v.2 = 0 from Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      map_zero,zero_apply,add_zero]
    change G.inner x.1
        (mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) Prod.fst x v)
        (mfderiv ((𝓡 n).prod (𝓡 0)) (𝓡 n) Prod.fst x w) = _
    rw [mfderiv_fst]
    rfl
  · intro x
    change f x.1 = f x.1 + _
    rw [show x.2 = 0 from Subsingleton.elim _ _,norm_zero]
    simp

end Paper
end AncientKRF
end
