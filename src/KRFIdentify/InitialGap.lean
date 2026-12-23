import KRFIdentify.FullGap
import KRFIdentify.Initial
import KRFRank.PointInitial

/-! # A rank criterion starting with just the terminal metric on the universal cover -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u v
namespace AncientKRF.Factor
set_option maxHeartbeats 3000000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}
variable {j : ℕ}
  {Z : Type u} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  [ConnectedSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z} {q : X}

open Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {a : SmoothRiemannianMetric (𝓡 n) M}
    {b : SmoothRiemannianMetric (𝓡 m) X}


open Backward

open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open Product
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

variable [LocallyPathConnectedSpace Z] [SemilocallySimplyConnectedSpace Z] [Inhabited Z]
  [SecondCountableTopology Z] [CompactSpace M]


theorem initial_exact_gap (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z) (hj : Preserves e (coverJ W) J U)
    (he : pullbackMetricCross (P.lifted.S.metric 0) e = a.prod b)
    {Q : SmoothRiemannianMetric (𝓡 m) X} (hQ : ExactForm Q U) :
    (SimplyConnectedSpace Z ∧ (∀ t ≤ 0, ∀ x, ricciRank (P.S.metric t) x = n) ∧
      ∃ (k : ℕ) (C : RicciFactor.{u} n (κ / unitVol m)), m = 2*k ∧
        CompactSpace C.N ∧ Product.Models C k P W) ∨
    (6 ≤ m ∧ ∀ t ≤ 0, ∀ x, n + 6 ≤ ricciRank (P.S.metric t) x) := by
  obtain ⟨a',b',_,_,hs⟩ := fixed_product e he hj hp.lifted.kahler hp.lifted.bk
  let p := Classical.arbitrary M
  let q := Classical.arbitrary X
  obtain ⟨F,G,hF,hG,hk,hb,hi,hk',hb',hi'⟩ := inherit_flows hp.lifted e hj hs p q
  subst a'
  subst b'
  by_cases hz : ∀ t ≤ 0, ∀ x, metricScalarAt (G.S.metric t) x = 0
  · obtain ⟨hF',_,hE⟩ := flat_factors hk hb hi hk' hb' hi'
      (product_noncollapsed hp.lifted.nc e hs) hz
    obtain ⟨k,hk,f,hf,hg⟩ := replace_flat e hj hs (hE q)
    let : SimplyConnectedSpace M := hF'.simply_of_compact
    let C : RicciFactor.{u} n (κ / unitVol m) := ⟨M,F,J,hF',hF'.compact_ricci_positive⟩
    let : CompactSpace C.N := inferInstanceAs (CompactSpace M)
    have hc : Product.Models C k P.lifted (coverJ W) := ⟨f,hf,hg⟩
    obtain ⟨hs',hd⟩ := hp.descend_compact_factor C hc
    exact Or.inl ⟨hs',hd.rank hp,k,C,hk,by infer_instance,hd⟩
  push Not at hz
  obtain ⟨t,ht,x,hx⟩ := hz
  have hne : metricRm04At (G.S.metric t) x ≠ 0 :=
    fun h0 => hx (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ h0)
  exact Or.inr (nonflat_holomorphic_gap hp e hj hs hk hb hi hk' hb' hi' hQ ht hne)

theorem descend_initial_rank (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z) (hj : Preserves e (coverJ W) J U)
    (he : pullbackMetricCross (P.lifted.S.metric 0) e = a.prod b)
    {ρ : X → ℝ} (hr : Sphere.StrictPSH b U ρ)
    {t : ℝ} (ht : t ≤ 0) {z : Z} (hl : ricciRank (P.S.metric t) z < n + 6) :
    SimplyConnectedSpace Z ∧ (∀ s ≤ 0, ∀ x, ricciRank (P.S.metric s) x = n) ∧
      ∃ (k : ℕ) (C : RicciFactor.{u} n (κ / unitVol m)), m = 2*k ∧
        CompactSpace C.N ∧ Product.Models C k P W := by
  obtain ⟨_,hb,_⟩ := geometry_slices e hj he (hp.lifted.kahler 0 le_rfl)
    (hp.lifted.bk 0 le_rfl) (Classical.arbitrary M) (Classical.arbitrary X)
  obtain ⟨Q,hQ⟩ := Sphere.Dolbeault.of_strict hb hr
  exact (initial_exact_gap hp e hj he (Q := Q) hQ).resolve_right
    (fun h => hl.not_ge (h.2 t ht z))

theorem theorem_3_3_of_initial_rank (hn : n < 4) (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z) (hj : Preserves e (coverJ W) J U)
    (he : pullbackMetricCross (P.lifted.S.metric 0) e = a.prod b)
    {ρ : X → ℝ} (hr : Sphere.StrictPSH b U ρ)
    {t : ℝ} (ht : t ≤ 0) {z : Z} (hl : ricciRank (P.S.metric t) z < n + 6) :
    Classification P W := by
  obtain ⟨_,h,_⟩ := descend_initial_rank hp e hj he hr ht hl
  exact hp.theorem_3_3_of_rank_lt_four (p := z) ht ((h t ht z).trans_lt hn)

end AncientKRF.Factor
end
