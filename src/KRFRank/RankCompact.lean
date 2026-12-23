import KRFRank.CompactFour

/-! # Compactness and descent in real Ricci rank below six -/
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


open TwoPlanes Backward


theorem Product.RicciFactor.compact_small {d : ℕ} (C : RicciFactor.{u} d κ)
    (he : Even d) (hd : d < 6) : CompactSpace C.N := by
  obtain ⟨a,ha⟩ := he
  rcases (show d = 0 ∨ d = 2 ∨ d = 4 by omega) with h|h|h
  · subst h
    let : Subsingleton C.N := Whole.point (𝓡 0) C.N (by simp)
    exact isCompact_univ_iff.mp Set.finite_univ.isCompact
  · exact (C.surface h).1.1
  · exact C.compact_four h

theorem AncientFlow.KappaSolution.compact_model_of_rank_lt_six (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 6) :
    CompactModel F J κ (ricciRank (F.S.metric t) p) := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓡 n)
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact (𝓡 n)

  obtain ⟨d,k,c,B,he,hd,hc,hr',hm⟩ := h.cover_model
  rw [hr' _ ht] at hr ⊢
  let : CompactSpace B.N := B.compact_small hd hr
  obtain ⟨hsc,hdesc⟩ := h.descend_compact_factor B hm
  exact ⟨hsc,k,c,B,he,hc,inferInstance,hdesc⟩

/-- At real rank four the compact factor is now realized downstairs.
Only Hermitian symmetry of the compact four-dimensional factor remains. -/
theorem AncientFlow.KappaSolution.rank_four_compact (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p = 4) :
    SimplyConnectedSpace M ∧ ∃ (k : ℕ) (B : RicciFactor.{u} 4 (κ / 4^k)),
      n = 4 + 2*k ∧ CompactSpace B.N ∧ Product.Models B k F J := by
  have hm := h.compact_model_of_rank_lt_six ht (hr.trans_lt (by decide))
  rw [hr] at hm
  obtain ⟨hsc,k,c,B,he,hc,hB,hm⟩ := hm
  subst c
  exact ⟨hsc,k,B,he,hB,hm⟩

omit [ConnectedSpace M] in
theorem Product.Models.compact_zero {d : ℕ} {B : RicciFactor.{u} d κ} [CompactSpace B.N]
    (hm : Product.Models B 0 F J) : CompactSpace M := by
  let : Subsingleton (CSpace 0) := by
    constructor
    intro x y
    ext i
    exact Fin.elim0 i
  let : CompactSpace (CSpace 0) := isCompact_univ_iff.mp Set.finite_univ.isCompact
  obtain ⟨e,_⟩ := hm
  exact e.surjective.compactSpace e.contMDiff.continuous

end AncientKRF
end
