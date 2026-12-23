import KRFRank.ProductBounds
import KRFRank.FactorNoncollapse
import KRFFactor.FixedProduct
import KRFFactor.Flat
import KRFRank.Pinching
import KRFRank.EarlierFlow

/-! # Noncollapsing on both factors of a compact product, on a common past interval -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {l m : ℕ} {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
  {κ δ : ℝ}

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {a : ℝ}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

variable [SigmaCompactSpace N] [SigmaCompactSpace X] [SigmaCompactSpace M]
  [ConnectedSpace N] [ConnectedSpace X]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {A : TangentJ (𝓡 l) N} {B : TangentJ (𝓡 m) X}

variable [NeZero l] [NeZero m]
open Backward

theorem Factor.kappa_of_pinching [ConnectedSpace M] (h : F.KappaSolution J κ)
    (ha : 0 < a)
    (hp : ∀ t ≤ 0, ∀ x v, a * F.S.scalar t x * (F.S.metric t).inner x v v ≤
      ricciTensor (F.S.metric t) x v v)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M) (hj : Preserves e J A B)
    {g' : ℝ → SmoothRiemannianMetric (𝓡 l) N}
    {k' : ℝ → SmoothRiemannianMetric (𝓡 m) X}
    (he : ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (g' t).prod (k' t)) :
    ∃ (L : AncientFlow (𝓡 l) N) (R : AncientFlow (𝓡 m) X) (c d : ℝ),
      L.KappaSolution A c ∧ R.KappaSolution B d ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = (L.S.metric t).prod (R.S.metric t) := by
  obtain ⟨L,R,hL,hR,hl,bl,dl,hr,br,dr⟩ :=
    inherit_flows h e hj he (Classical.arbitrary N) (Classical.arbitrary X)
  rw [← hL,← hR] at he
  let δ := min 1 (Real.sqrt a)
  have hd : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr ha)
  have hd' : δ^2 ≤ a :=
    (pow_le_pow_left₀ hd.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt ha.le)
  let : IsManifold (𝓡 l) 1 N := IsManifold.of_le (I := 𝓡 l) (n := ∞) (by decide)
  let : IsManifold (𝓡 m) 1 X := IsManifold.of_le (I := 𝓡 m) (n := ∞) (by decide)
  have hn (t : ℝ) (ht : t ≤ 0) :
      SliceNoncollapsed (L.S.metric t) (κ / unitVol m * δ^l) ∧
      SliceNoncollapsed (R.S.metric t) (κ / unitVol l * δ^m) := by
    have nc := (h.nc t ht).cross e
    rw [he _ ht] at nc
    exact factor_nc (L.complete _ ht) (R.complete _ ht)
      (ricci_lower (hl t ht) (bl t ht)) (ricci_lower (hr t ht) (br t ht))
      nc hd (min_le_left _ _) (product_pinched e (he t ht) (hl t ht) (hr t ht) (bl t ht)
        (br t ht) (hp t ht) (fun x => (h.curvature ht x).1) hd')
  exact ⟨L,R,_,_,⟨hl,bl,uniform_of_type dl,fun t ht => (hn t ht).1⟩,
    ⟨hr,br,uniform_of_type dr,fun t ht => (hn t ht).2⟩,he⟩

theorem AncientFlow.KappaSolution.compact_split_before [ConnectedSpace M] [CompactSpace M]
    [CompactSpace N] (h : F.KappaSolution J κ) {b : ℝ} (hb : b ≤ 0)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M) (hj : Preserves e J A B)
    (he : pullbackMetricCross (F.S.metric b) e = g.prod k) :
    ∃ (s : ℝ) (_ : s ≤ b) (L : AncientFlow (𝓡 l) N) (R : AncientFlow (𝓡 m) X) (c d : ℝ),
      L.KappaSolution A c ∧ R.KappaSolution B d ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric (s+t)) e = (L.S.metric t).prod (R.S.metric t) := by
  have he' : pullbackMetricCross ((F.endingAt hb).S.metric 0) e = g.prod k := by
    rw [AncientFlow.endingAt_metric,add_zero,he]
  obtain ⟨g',k',_,_,hh⟩ := fixed_product e he' hj (h.endingAt hb).kahler (h.endingAt hb).bk
  obtain ⟨a,ha,hpin⟩ := uniform_pinching h
  obtain ⟨T,hT⟩ := eventually_atTop.1 hpin
  let s := min b (-T)
  have hsb : s ≤ b := min_le_left _ _
  have hs := hsb.trans hb
  refine ⟨s,hsb,?_⟩
  apply kappa_of_pinching (h.endingAt hs) ha _ e hj (g' := fun t => g' (s+t-b))
    (k' := fun t => k' (s+t-b))
  · intro t ht
    have ht' := hh (s+t-b) (by linarith)
    rw [AncientFlow.endingAt_metric,show b+(s+t-b) = s+t by ring] at ht'
    exact ht'
  intro t ht x v
  have hu := hT (-(s+t)) (by linarith only [ht,show s ≤ -T from min_le_right _ _]) x v
  rw [neg_neg] at hu
  exact hu

end AncientKRF
end
