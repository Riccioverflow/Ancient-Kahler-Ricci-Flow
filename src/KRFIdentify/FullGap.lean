import KRFFactor.SliceTransfer
import KRFIdentify.CompactBound
import KRFIdentify.CompactProduct
import KRFIdentify.RankGap

/-! # Excluding equality in the rank bound using the whole compact slice -/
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
variable {a : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    {b : ℝ → SmoothRiemannianMetric (𝓡 m) X}


open Backward

open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open Product
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

variable [LocallyPathConnectedSpace Z] [SemilocallySimplyConnectedSpace Z] [Inhabited Z]
  [SecondCountableTopology Z] [CompactSpace M]


open DifferentialGeometry.Topology.Morse


attribute [local instance] Sphere.PositiveFactor.topology Sphere.PositiveFactor.charted
  Sphere.PositiveFactor.smooth Sphere.PositiveFactor.t2 Sphere.PositiveFactor.sigma
  Sphere.PositiveFactor.simply Sphere.PositiveFactor.compact

omit [CompactSpace M] in
theorem nonflat_positive_slice (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.lifted.S.metric t) e =
      (F.S.metric t).prod (G.S.metric t))
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    {Q : SmoothRiemannianMetric (𝓡 m) X} (hQ : ExactForm Q U)
    {s : ℝ} (hs : s ≤ 0) {y : X} (hy : metricRm04At (G.S.metric s) y ≠ 0) :
    ∃ d : ℕ, 4 ≤ d ∧ d + 2 ≤ m ∧
      ∃ (C : Sphere.PositiveFactor.{v} d) (t : ℝ) (f : C.N → X),
        t ≤ 0 ∧ ContMDiff 𝓘(ℝ,MorseModel d) (𝓡 m) ∞ f ∧
          ∀ x, ∀ v : TangentSpace 𝓘(ℝ,MorseModel d) x, v ≠ 0 →
            let w := mfderiv 𝓘(ℝ,MorseModel d) (𝓡 m) f x v
            0 < ricciTensor (G.S.metric t) (f x) w w := by
  let p := Classical.arbitrary M
  let q := Classical.arbitrary X
  let : T2Space (TangentBundle (𝓡 n) M) := inferInstance
  let : T2Space (TangentBundle (𝓡 m) X) := inferInstance
  let T (i : ℕ) := (i:ℝ) + 1
  have ht : ∀ i, 0 < T i := by intro i; unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨c,B,u,hkB,hbB,hc,hsol,hpr,hbd,hnf,_⟩ :=
    nonflat_shrinker hp.lifted e he hk hb hi hk' hb' hi' hs hy p q ht hu
  have hS : Sphere.Shrinker c.P B u :=
    ⟨c.conn,c.complete,hkB,hbB,hsol,hpr,hbd,hnf⟩
  obtain ⟨d,hd,hm,C,f,hf,hr⟩ := c.slice_of_exact hS hc (hk' 0 le_rfl) hQ
  obtain ⟨i,hsm,hpos⟩ := (c.transfer_slice hk' hb' C.positive hf.smooth hf.isometry hr).exists
  exact ⟨d,hd,hm,C,-T (c.σ i),c.D i ∘ f,neg_nonpos.mpr (ht _).le,hsm,hpos⟩

theorem nonflat_holomorphic_gap (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z)
    (hj : Preserves e (coverJ W) J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.lifted.S.metric t) e =
      (F.S.metric t).prod (G.S.metric t))
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    {Q : SmoothRiemannianMetric (𝓡 m) X} (hQ : ExactForm Q U)
    {s : ℝ} (hs : s ≤ 0) {y : X} (hy : metricRm04At (G.S.metric s) y ≠ 0) :
    6 ≤ m ∧ ∀ t ≤ 0, ∀ x, n + 6 ≤ ricciRank (P.S.metric t) x := by
  obtain ⟨d,hd,hm,C,t,f,ht,hf,hpos⟩ :=
    nonflat_positive_slice hp e he hk hb hi hk' hb' hi' hQ hs hy
  let p := Classical.arbitrary M
  let q := Classical.arbitrary C.N
  have hr := product_rank_bound e he hk hb ht p (f q)
    (mfderiv 𝓘(ℝ,MorseModel d) (𝓡 m) f q).toLinearMap (hpos q)
  obtain ⟨r,k,a,B,_,⟨l,hl⟩,_,hR,hmodel⟩ := hp.cover_model
  rw [P.rank_lifted,hR _ ht] at hr
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ,MorseModel d) q) = d := by
    change Module.finrank ℝ (MorseModel d) = d
    simp [MorseModel]
  have hne : n + d ≠ r := by
    intro h
    let : CompactSpace B.N := compact_of_product_slice hmodel e he hk hb
      (by simpa only [show Module.finrank ℝ (MorseModel d) = d by simp [MorseModel]] using h)
      ht hf hpos
    have hx := compact_factor_bound hmodel e hj (hk' 0 le_rfl).square hQ
    omega
  obtain ⟨b,hb⟩ := Sphere.kahler_even (hk 0 le_rfl) p
  refine ⟨by omega,?_⟩
  intro u hu x
  rw [hR _ hu]
  omega

end AncientKRF.Factor
end
