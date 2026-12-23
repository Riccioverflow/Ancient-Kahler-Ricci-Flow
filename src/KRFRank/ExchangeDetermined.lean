import KRFRank.ExchangePropagation

/-! # The derivative of one coordinate determines a global exchange isometry -/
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

namespace Rectangles
variable {m : M → M → M}

local notation "I₂" => ModelWithCorners.prod (𝓡 n) (𝓡 n)

theorem RectangleLaw.derivative (h : RectangleLaw m) (hi : Rigid (g.prod g) (exchange m))
    (p : M) (u v : En) :
    mfderiv I₂ I₂ (exchange m) (p,p) (u,v) =
      (coordEnd m p u + (v - coordEnd m p v),coordEnd m p v + (u - coordEnd m p u)) := by
  let f := fun z : M × M => m z.1 z.2
  have hf : MDifferentiable I₂ I₁ f :=
    mdifferentiable_fst.comp (hi.smooth.mdifferentiable (by simp))
  let A : En × En →L[ℝ] En := mfderiv I₂ I₁ f (p,p)
  have hl (w : En) : A (w,0) = coordEnd m p w := by
    have hb : MDifferentiable I₁ I₂ (fun x : M => (id x,p)) :=
      mdifferentiable_id.prodMk mdifferentiable_const
    have he := mfderiv_comp_apply p (hf _) (hb p) w
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_id,mfderiv_const] at he
    exact he.symm
  have hd (w : En) : A (w,w) = w := by
    have he : f ∘ (fun x : M => (id x,id x)) = id := funext h.diag
    have hq := congrArg (fun a : M → M => mfderiv I₁ I₁ a p w) he
    dsimp only at hq
    rw [mfderiv_comp_apply p (hf _) ((mdifferentiable_id.prodMk mdifferentiable_id) p),
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id,mfderiv_id] at hq
    exact hq
  have he (z w : En) : A (z,w) = coordEnd m p z + (w - coordEnd m p w) := by
    rw [show (z,w) = (z,0) + ((w,w) - (w,0)) by simp, map_add,map_sub,hl,hd,hl]
  have hs : MDifferentiable I₂ I₂ (@Prod.swap M M) := mdifferentiable_snd.prodMk mdifferentiable_fst
  change mfderiv I₂ I₂ (fun z => (f z,(f ∘ Prod.swap) z)) (p,p) (u,v) = _
  rw [mfderiv_prodMk (hf _) ((hf.comp hs) _),mfderiv_comp _ (hf _) (hs _)]
  have ht : mfderiv I₂ I₂ (@Prod.swap M M) (p,p) (u,v) = (v,u) := by
    change mfderiv I₂ I₂ (fun z => (z.2,z.1)) (p,p) (u,v) = _
    rw [mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst,mfderiv_fst,mfderiv_snd]
    rfl
  exact Prod.ext (he u v) ((congrArg A ht).trans (he v u))

theorem RectangleLaw.eq_of_coordEnd [ConnectedSpace M] {l : M → M → M}
    (h : RectangleLaw m) (hl : RectangleLaw l) (hi : Rigid (g.prod g) (exchange m))
    (hj : Rigid (g.prod g) (exchange l)) {p : M}
    (he : coordEnd (n := n) m p = coordEnd (n := n) l p) : m = l := by
  have hd : mfderiv I₂ I₂ (exchange m) (p,p) = mfderiv I₂ I₂ (exchange l) (p,p) := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    have ht := h.derivative hi p u v
    rw [he] at ht
    exact ht.trans (hl.derivative hj p u v).symm
  have hx : exchange m (p,p) = exchange l (p,p) := by simp [exchange,h.diag,hl.diag]
  funext x y
  exact congrArg Prod.fst (rigid_open isOpen_univ isPreconnected_univ (mem_univ (p,p))
    (fun z _ => hi z) (fun z _ => hj z) hx hd (mem_univ (x,y)))

end Rectangles
end AncientKRF
end
