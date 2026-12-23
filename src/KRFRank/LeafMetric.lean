import KRFRank.LeafProduct
import KRFFactor.SliceMetric

/-! # The metric in the two global leaf coordinates is a product -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] 

open TwoPlanes Rectangles
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

namespace TwoPlanes.TangentReflection
variable {D : TangentReflection g} {c : ℝ} {m : M → M → M}

local notation "I₂" => ModelWithCorners.prod (𝓡 n) (𝓡 n)
variable {k j : ℕ}
local notation "I₄" => ModelWithCorners.prod (𝓡 k) (𝓡 j)

variable {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin j)) X] [IsManifold (𝓡 j) ∞ X] [T2Space X]
  {e : (N × X) ≃ₘ⟮(𝓡 k).prod (𝓡 j),𝓡 n⟯ M}

open Factor
namespace MetricProduct

theorem fixed_blocks (h : D.MetricProduct c m)
    (he : ∀ x y, m (e x) (e y) = e (x.1,y.2)) (p : N) (q : X) :
    pullbackMetricCross g e =
      (sliceLeft (pullbackMetricCross g e) q).prod (sliceRight (pullbackMetricCross g e) p) := by
  let l : N × X → N × X := Prod.map id (fun _ => q)
  let r : N × X → N × X := Prod.map (fun _ => p) id
  let a := fun u => (e u,e (p,q))
  let b := fun u => (e (l u),e (r u))
  have hl : MDifferentiable I₄ I₄ l := mdifferentiable_fst.prodMk mdifferentiable_const
  have hr : MDifferentiable I₄ I₄ r := mdifferentiable_const.prodMk mdifferentiable_snd
  have hf := e.contMDiff.mdifferentiable (by simp)
  have ha : MDifferentiable I₄ I₂ a := hf.prodMk mdifferentiable_const
  have hb : Rectangles.exchange m ∘ a = b := funext fun z => Prod.ext (he z (p,q)) (he (p,q) z)
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hi (v w : TangentSpace I₄ z) :
      (g.prod g).inner (a z) (mfderiv I₄ I₂ a z v) (mfderiv I₄ I₂ a z w) =
      (g.prod g).inner (b z) (mfderiv I₄ I₂ b z v) (mfderiv I₄ I₂ b z w) := by
    rw [← hb,mfderiv_comp_apply z (h.iso.smooth.mdifferentiable (by simp) _) (ha z),
      mfderiv_comp_apply z (h.iso.smooth.mdifferentiable (by simp) _) (ha z)]
    exact (h.iso _).2 _ _
  have hd (v : TangentSpace I₄ z) :
      mfderiv I₄ I₂ b z v =
        (mfderiv I₄ I₁ e (z.1,q) (v.1,0),mfderiv I₄ I₁ e (p,z.2) (0,v.2)) := by
    change mfderiv I₄ I₂ (fun x => ((e ∘ l) x,(e ∘ r) x)) z v = _
    rw [mfderiv_prodMk ((hf.comp hl) z) ((hf.comp hr) z),
      mfderiv_comp z (hf _) (hl z),mfderiv_comp z (hf _) (hr z)]
    dsimp only [l,r]
    rw [mfderiv_prodMap mdifferentiableAt_id mdifferentiableAt_const,
      mfderiv_prodMap mdifferentiableAt_const mdifferentiableAt_id,
      mfderiv_id,mfderiv_id,mfderiv_const,mfderiv_const]
    rfl
  have hh := hi v w
  rw [hd,hd,SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner] at hh
  dsimp only [a] at hh
  rw [mfderiv_prodMk (hf z) mdifferentiableAt_const,mfderiv_const] at hh
  rw [SmoothRiemannianMetric.prod_inner,sliceLeft_inner,sliceRight_inner,
    pullbackMetricCross_inner,pullbackMetricCross_inner,pullbackMetricCross_inner]
  exact (show g.inner (e z) (mfderiv I₄ I₁ e z v) (mfderiv I₄ I₁ e z w) =
    g.inner (e z) (mfderiv I₄ I₁ e z v) (mfderiv I₄ I₁ e z w) + g.inner (e (p,q)) 0 0 by
      rw [map_zero,add_zero]).trans hh

end MetricProduct
end TwoPlanes.TangentReflection
end AncientKRF
end
