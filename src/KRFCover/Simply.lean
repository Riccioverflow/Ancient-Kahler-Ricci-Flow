import KRFCover.Compact
import KRFCover.Deck
import KRFCover.Positive

/-! # Compact κ-solutions of positive holomorphic sectional curvature -/
noncomputable section
open Bundle Manifold Function
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF.Cover
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- The finite covering argument also applies without a Euclidean factor.
Only the holomorphic sectional curvature at one time needs to be positive. -/
theorem simply_of_positive_at [CompactSpace M] (h : F.KappaSolution J κ) {τ : ℝ} (hτ : τ ≤ 0)
    (hp : PositiveHolomorphic (F.S.metric τ) J) : SimplyConnectedSpace M := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  let : CompactSpace (UniversalCover M) := compact_cover h
  let A := coverJ J
  let e := Diffeomorph.refl (𝓡 n) (UniversalCover M) ∞
  have he (x : UniversalCover M) (v : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) e x (A x v) = coverJ J (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
    change mfderiv (𝓡 n) (𝓡 n) id x (A x v) = A x (mfderiv (𝓡 n) (𝓡 n) id x v)
    rw [mfderiv_id]
    rfl
  have hj := (h.kahler τ hτ).universalCover
  have hpos : PositiveHolomorphic (liftedMetric (F.S.metric τ)) A := by
    intro x v hv
    rw [(liftedMetric (F.S.metric τ)).symm,← eq_inner_riem,metricRm_lifted,eq_inner_riem,
      (F.S.metric τ).symm]
    exact hp (proj x) v hv
  have ht (a : FundamentalGroup M (default : M)) : a = 1 := by
    obtain ⟨Φ,_,_,_,ha,hΦ,hg⟩ := deck_on_model h e (fun x v => A x v) he a
    have h0 := hg τ
    unfold e at h0
    rw [pullbackMetricCross_refl] at h0
    obtain ⟨x,hx⟩ := fixed_point hj hpos Φ (by
      intro x v w
      rw [← pullbackMetricCross_inner,h0]) hΦ
    exact (deckAct_eq_self_iff (e x)).mp ((ha x).symm.trans (congrArg e hx))
  exact (project_model (J := J) ht e (fun x v => A x v) he).1

theorem simply_of_positive [CompactSpace M] (h : F.KappaSolution J κ)
    (hp : PositiveHolomorphic (F.S.metric 0) J) : SimplyConnectedSpace M :=
  simply_of_positive_at h le_rfl hp

end AncientKRF.Cover
end
