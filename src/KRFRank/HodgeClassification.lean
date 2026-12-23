import KRFRank.PositiveDiscriminant
import KRFRank.HodgeNormalization
import KRFRank.RankFourPositive

/-! # Classification when the compact surface volume polynomial has distinct roots -/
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


open TwoPlanes


variable [CompactSpace M]

theorem AncientFlow.KappaSolution.product_of_discriminant_four (h : F.KappaSolution J κ)
    (hd : n = 4) (hn : ricciDiscriminant (F.S.metric 0) ≠ 0)
    {t : ℝ} (ht : t < 0) (x : M) : ∃ e, ProductAt (F.S.metric t) J x e := by
  by_contra hx
  apply hn
  rw [← h.discriminant_four hd ht.le]
  apply discriminant_of_section (h.kahler t ht.le) (by simpa using hd)
  intro y
  by_contra hy
  exact hx (h.product_past_four hd ht ((h.product_iff_section_four hd ht y).mpr hy) t le_rfl x)

theorem AncientFlow.KappaSolution.theorem_3_3_of_discriminant_four
    (h : F.KappaSolution J κ) (hd : n = 4) {t : ℝ} (ht : t ≤ 0)
    (hn : ricciDiscriminant (F.S.metric t) ≠ 0) :
    Classification F J := by
  rw [h.discriminant_four hd ht] at hn
  have hb : (-1:ℝ) < 0 := by norm_num
  exact h.theorem_3_3_of_product_four hd hb
    (h.product_of_discriminant_four hd hn hb (Classical.arbitrary M))

theorem AncientFlow.KappaSolution.theorem_3_3_of_no_potential_four
    (h : F.KappaSolution J κ) (hd : n = 4) {t : ℝ} (ht : t ≤ 0)
    (hn : ¬ ∃ f : C^∞⟮𝓡 n,M;ℝ⟯,
      RicciPotential (F.S.metric t) J f (meanScalarCurvature (F.S.metric t))) :
    Classification F J := by
  exact h.theorem_3_3_of_discriminant_four hd le_rfl (mt (h.potential_iff_four hd ht).mpr hn)

theorem AncientFlow.KappaSolution.theorem_3_3_of_distinct_roots_four
    (h : F.KappaSolution J κ) (hd : n = 4)
    (hn : ¬ ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, t ≤ 0 →
      totalVolume F t = integratedDensity F 0 / 2 * (T - t)^2) :
    Classification F J := by
  apply h.theorem_3_3_of_discriminant_four hd le_rfl
  intro hz
  obtain ⟨T,hT,hq⟩ := h.normalization_four hd hz
  exact hn ⟨T,hT,fun t ht => (hq t ht).1⟩

end AncientKRF
end
