import KRFRank.TheoremFour

/-! # Theorem 3.3 in arbitrary dimension when the real Ricci rank is at most four -/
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


theorem AncientFlow.KappaSolution.theorem_3_3_four (h : F.KappaSolution J κ)
    (hd : n = 4) : Classification F J :=
  classified_four h hd

theorem Product.RicciFactor.symmetric_four {d : ℕ} (B : RicciFactor.{u} d κ)
    (hd : d = 4) : CompactHermitianSymmetric B.flow B.complex := by
  have ht : Classification B.flow B.complex := B.solution.theorem_3_3_four hd
  exact (B.symmetric_iff_parallel (by omega)).mpr
    (B.solution.classification_iff_parallel_past.mp ht)

theorem AncientFlow.KappaSolution.classification_or_large (h : F.KappaSolution J κ) :
    Classification F J ∨
      ∃ (d k : ℕ) (B : RicciFactor.{u} d (κ / 4^k)), n = d + 2*k ∧ Even d ∧
        6 ≤ d ∧ (∀ t ≤ 0, ∀ p, ricciRank (F.S.metric t) p = d) ∧
        ¬ Classification B.flow B.complex := by
  rcases h.classification_or_factor with hh | ⟨d,k,c,B,he,hd,hle,hc,hr,hn⟩
  · exact .inl hh
  subst c
  have hne : d ≠ 4 := fun h4 => hn (B.symmetric_four h4)
  have hh : ¬ Classification B.flow B.complex := fun hb =>
    hn ((B.symmetric_iff_parallel (by omega)).mpr (B.solution.classification_iff_parallel_past.mp hb))
  refine .inr ⟨d,k,B,he,hd,?_,hr,hh⟩
  obtain ⟨a,ha⟩ := hd
  omega

theorem AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_six (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 6) :
    Classification F J := by
  rcases h.classification_or_large with hh | ⟨d,_,_,_,_,hle,he,_⟩
  · exact hh
  exact (hr.not_ge (hle.trans_eq (he t ht p).symm)).elim

theorem AncientFlow.KappaSolution.theorem_3_3_low_dim (h : F.KappaSolution J κ)
    (hd : n < 6) : Classification F J := by
  rcases h.classification_or_large with hh | ⟨d,k,_,he,_,hle,_,_⟩
  · exact hh
  omega

end AncientKRF
end
