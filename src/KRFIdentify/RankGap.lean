import KRFIdentify.ProductRank
import KRFIdentify.RankTransfer

/-! # A gap of at least four in the Ricci rank for a nonflat exact factor -/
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

theorem nonflat_rank_gap (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ UniversalCover Z)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.lifted.S.metric t) e =
      (F.S.metric t).prod (G.S.metric t))
    (hk : F.Kahler J) (hb : F.HasBK J) (hi : F.IsTypeI)
    (hk' : G.Kahler U) (hb' : G.HasBK U) (hi' : G.IsTypeI)
    {Q : SmoothRiemannianMetric (𝓡 m) X} (hQ : ExactForm Q U)
    {s : ℝ} (hs : s ≤ 0) {y : X} (hy : metricRm04At (G.S.metric s) y ≠ 0) :
    6 ≤ m ∧ ∀ t ≤ 0, ∀ x, n + 4 ≤ ricciRank (P.S.metric t) x := by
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
  obtain ⟨d,hd,hm,z,A,hA⟩ := c.directions_of_exact hS hc (hk' 0 le_rfl) hQ
  obtain ⟨i,hpos⟩ := (c.transfer_positive hk' hb' hkB hbB z A hA).exists
  have h₀ := neg_nonpos.mpr (ht (c.σ i)).le
  have hr := product_rank_bound e he hk hb h₀ p (c.D i z) ((c.dmap i z).comp A) hpos
  obtain ⟨r,_,_,_,_,_,_,hR,_⟩ := hp.cover_model
  rw [P.rank_lifted,hR _ h₀] at hr
  have hdim : Module.finrank ℝ (MorseModel d) = d := by simp [MorseModel]
  refine ⟨by omega,?_⟩
  intro t ht' x
  rw [hR t ht']
  omega

end AncientKRF.Factor
end
