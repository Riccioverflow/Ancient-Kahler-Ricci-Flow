import KRFRank.SolitonFactor

/-! # The positive Ricci factor of a κ-solution with a shrinking terminal slice -/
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

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

/-- A nonflat shrinking terminal metric forces the positive factor to be compact.
The isometry on the original manifold applies to the entire ancient family. -/
theorem AncientFlow.KappaSolution.shrinking_product
    (h : F.KappaSolution J κ) {f : C^∞⟮𝓡 n,M; ℝ⟯}
    (hs : gradientRicciSoliton (F.S.metric 0) f 1)
    (hn : ∃ x, 0 < metricScalarAt (F.S.metric 0) x) :
    SimplyConnectedSpace M ∧
    ∃ (d k : ℕ) (c : ℝ) (B : RicciFactor.{u} d c),
      n = d + 2*k ∧ Even d ∧ 2 ≤ d ∧ c = κ / 4^k ∧
      (∀ t ≤ 0, ∀ x, ricciRank (F.S.metric t) x = d) ∧
      CompactSpace B.N ∧ Sphere.Curved (B.flow.S.metric 0) B.complex ∧
      Product.Models B k F J := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)
  obtain ⟨d,k,c,B,he,hd,hc,hr,hm⟩ := h.cover_model
  obtain ⟨p,hp⟩ := hn
  have hd0 : d ≠ 0 := fun hz =>
    hp.ne' (scalar_zero_of_rank_zero p ((hr 0 le_rfl p).trans hz))
  obtain ⟨_,hf⟩ := gradientRicciSoliton_exists_normalized (F.complete 0 le_rfl) hs zero_lt_one
  rw [scaleMetric_one_eq] at hf
  have hl := normalizedGradientRicciSoliton_liftedMetric hf
  obtain ⟨_,ha⟩ := hm.left_soliton hl.2.1
  have hb := B.curved_at_zero (Nat.pos_of_ne_zero hd0) ha
  let hB : CompactSpace B.N := hb.compact (B.positive 0 le_rfl)
  obtain ⟨hu,hm'⟩ := h.descend_compact_factor B hm
  refine ⟨hu,d,k,c,B,he,hd,?_,hc,hr,hB,hb,hm'⟩
  obtain ⟨a,ha⟩ := hd
  omega

end AncientKRF
end
