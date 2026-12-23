import FullKRF.RealProductInherit
import FullKRF.RealFixedExchange
import KRFRank.ProductTopology

/-! # Two lower dimensional simply connected ancient flows and one isometry on the entire closed past -/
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

open Product TwoPlanes Factor Rectangles

structure RealLeaf (k : ℕ) where
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin k)) X]
  [manifold : IsManifold (𝓡 k) ∞ X]
  [t2 : T2Space X]
  [sigma : SigmaCompactSpace X]
  [simply : SimplyConnectedSpace X]
  flow : AncientFlow (𝓡 k) X
  pic : WeakPIC2 flow
  typeI : flow.IsTypeI

attribute [instance] RealLeaf.top RealLeaf.charts RealLeaf.manifold RealLeaf.t2
  RealLeaf.sigma RealLeaf.simply

structure FlowSplit (F : AncientFlow (𝓡 n) M) where
  k : ℕ
  l : ℕ
  left : 0 < k
  right : 0 < l
  dim : k + l = n
  A : RealLeaf.{u} k
  B : RealLeaf.{u} l
  e : (A.X × B.X) ≃ₘ⟮(𝓡 k).prod (𝓡 l),𝓡 n⟯ M
  metric : ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e =
    (A.flow.S.metric t).prod (B.flow.S.metric t)

theorem FlowSplit.product_nc (S : FlowSplit F) (h : F.Noncollapsed κ) :
    ∀ t ≤ 0, SliceNoncollapsed
      ((S.A.flow.S.metric t).prod (S.B.flow.S.metric t)) κ :=
  product_noncollapsed (F := S.A.flow) (G := S.B.flow) h S.e S.metric

variable [SimplyConnectedSpace M]

theorem split_of_fixed (hp : WeakPIC2 F) (hI : F.IsTypeI) {m : M → M → M}
    (h : Rectangles.Fixed F m) : Nonempty (FlowSplit F) := by
  obtain ⟨⟨s,_,D,k,l,hk,hl,ha,hb,hm⟩,hi⟩ := h
  let p := Classical.arbitrary M
  obtain ⟨a,b,h₁,h₂,e,he⟩ := hm.diffeomorphism ha hb p
  let x : Leaf m p := ⟨p,hm.law.diag _⟩
  let y : Leaf (Function.swap m) p := ⟨p,hm.law.diag _⟩
  obtain ⟨⟨ht₁,hc₁⟩,⟨ht₂,hc₂⟩⟩ := product_topology e.toHomeomorph x y
  have hd : k + l = n := by
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      (e.mfderivToContinuousLinearEquiv (by simp) (x,y)).toLinearEquiv.finrank_eq
    simpa only [Module.finrank_prod,finrank_euclideanSpace_fin] using hdim
  let g := fun t => sliceLeft (pullbackMetricCross (F.S.metric t) e) y
  let k' := fun t => sliceRight (pullbackMetricCross (F.S.metric t) e) x
  have hf (t : ℝ) (ht : t ≤ 0) : pullbackMetricCross (F.S.metric t) e = (g t).prod (k' t) :=
    blocks_of_exchange (hi t ht) he x y
  obtain ⟨L,R,hL,hR,hlp,hli,hrp,hri⟩ := hp.inherit_product hI e hf x y
  rw [← hL,← hR] at hf
  let A : RealLeaf.{u} k := ⟨Leaf m p,L,hlp,hli⟩
  let B : RealLeaf.{u} l := ⟨Leaf (Function.swap m) p,R,hrp,hri⟩
  exact ⟨⟨k,l,hk,hl,hd,A,B,e,hf⟩⟩

theorem RealKappa.split_noncompact [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hd : 3 ≤ n) : Nonempty (FlowSplit F) := by
  obtain ⟨m,hm⟩ := h.fixed_exchange_noncompact hi hd
  exact split_of_fixed h.pic hi hm

end Paper
end AncientKRF
end
