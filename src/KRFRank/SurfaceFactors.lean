import KRFRank.LeafComplex
import KRFRank.EarlierFlow
import KRFFactor.FixedProduct
import KRFFactor.Inherit

/-! # One fixed holomorphic product for the entire past of a product-type slice -/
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
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}



open TwoPlanes Factor Rectangles
local notation "I₄" => ModelWithCorners.prod (𝓡 2) (𝓡 2)


structure CompactSurface where
  N : Type u
  [topology : TopologicalSpace N]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [smooth : IsManifold (𝓡 2) ∞ N]
  [t2 : T2Space N]
  [sigma : SigmaCompactSpace N]
  [connected : ConnectedSpace N]
  [compact : CompactSpace N]
  flow : AncientFlow (𝓡 2) N
  complex : TangentJ (𝓡 2) N
  kahler : flow.Kahler complex
  bk : flow.HasBK complex
  decay : flow.IsTypeI

attribute [local instance] CompactSurface.topology CompactSurface.charted CompactSurface.smooth
  CompactSurface.t2 CompactSurface.sigma CompactSurface.connected CompactSurface.compact

def SurfaceFactors (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (A B : CompactSurface.{u}) : Prop :=
  ∃ e : (A.N × B.N) ≃ₘ⟮I₄,𝓡 n⟯ M, Preserves e J A.complex B.complex ∧
    ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (A.flow.S.metric t).prod (B.flow.S.metric t)

theorem AncientFlow.KappaSolution.surface_factors [CompactSpace M] (h : F.KappaSolution J κ)
    (hd : n = 4) {D : PlaneOrder (F.S.metric 0) J} {m : M → M → M}
    (hm : D.reflection.MetricProduct 1 m) :
    ∃ A B, SurfaceFactors F J A B := by
  let p := Classical.arbitrary M
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  obtain ⟨a,b,ha,hb,e,he⟩ := hm.diffeomorphism
    (D.project_frame hn (by norm_num)) (D.project_frame hn (by norm_num)) p
  let : CompactSpace (Leaf m p) := hm.law.compact hm.smooth.continuous p
  let : CompactSpace (Leaf (Function.swap m) p) := hm.swap.law.compact hm.swap.smooth.continuous p
  let : ConnectedSpace (Leaf m p) := hm.law.connected hm.smooth.continuous p
  let : ConnectedSpace (Leaf (Function.swap m) p) := hm.swap.law.connected hm.swap.smooth.continuous p
  let x : Leaf m p := ⟨p,hm.law.diag _⟩
  let y : Leaf (Function.swap m) p := ⟨p,hm.law.diag _⟩
  obtain ⟨A,B,hj⟩ := PlaneOrder.MetricProduct.complex_product hm hn (h.kahler _ le_rfl) he x y
  obtain ⟨l,r,_,_,ht⟩ := fixed_product (F := F) e (hm.fixed_blocks he x y) hj h.kahler h.bk
  obtain ⟨L,R,hL,hR,hl,bl,dl,hr,br,dr⟩ := inherit_flows h e hj ht x y
  refine ⟨{ N := Leaf m p, flow := L, complex := A, kahler := hl, bk := bl, decay := dl },
    { N := Leaf (Function.swap m) p, flow := R, complex := B, kahler := hr, bk := br, decay := dr },
    e,hj,?_⟩
  change ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (L.S.metric t).prod (R.S.metric t)
  rw [hL,hR]
  exact ht

theorem AncientFlow.KappaSolution.surface_factors_four [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) :
    ∃ A B, SurfaceFactors (F.endingAt hb.le) J A B := by
  have hs : ∃ (D : PlaneOrder ((F.endingAt hb.le).S.metric 0) J) (m : M → M → M),
      D.reflection.MetricProduct 1 m := by
    rw [AncientFlow.endingAt_metric,add_zero]
    exact h.metric_product_four hd hb hp le_rfl
  obtain ⟨D,m,hm⟩ := hs
  exact (h.endingAt hb.le).surface_factors hd hm

end AncientKRF
end
