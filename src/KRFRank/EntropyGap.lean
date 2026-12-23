import KRFRank.EntropyFlow
import KRFRank.RankFourNormalized

/-! # A uniform backward entropy gap would be necessary for a counterexample -/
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

open EntropyRigidity
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator

variable [CompactSpace M] {T : ℝ}


theorem TwoPlanes.NormalizedSurface.entropy_gap (hn : NormalizedSurface F J T)
    (h : F.KappaSolution J κ) (hd : n = 4) (hf : ¬ Classification F J) :
    ∃ b : ℝ, b < 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ b,
      muSmooth (F.S.metric t) (T-t) ≤ (↑(ceiling (F.S.metric t) (T-t) - ε) : EReal) := by
  obtain ⟨b,hb,hg⟩ := (h.normalized_of_failure_four hd hf).2.2
  obtain ⟨x,hx⟩ := hg b le_rfl
  have hr : ¬ ∀ y z, metricScalarAt (F.S.metric b) y = metricScalarAt (F.S.metric b) z := by
    intro hr
    have he : F.S.scalar b = fun _ => F.S.scalar b x := funext fun y => hr y x
    rw [he,gradientFun_const] at hx
    exact hx rfl
  have he := mu_lt_ceiling (sub_pos.mpr (hb.trans hn.1)) hr
  rw [hn.ceiling_constant h hd hb.le] at he
  obtain ⟨a,h₁,h₂⟩ := EReal.exists_between_coe_real he
  refine ⟨b,hb,_,sub_pos.mpr (EReal.coe_lt_coe_iff.mp h₂),fun t ht => ?_⟩
  rw [hn.ceiling_constant h hd (ht.trans hb.le),sub_sub_cancel]
  exact (F.mu_mono (by omega) hn.1 ht hb).trans h₁.le

theorem TwoPlanes.NormalizedSurface.classification_of_entropy (hn : NormalizedSurface F J T)
    (h : F.KappaSolution J κ) (hd : n = 4)
    (he : ∀ b : ℝ, b < 0 → ∀ ε : ℝ, 0 < ε → ∃ t ≤ b,
      (↑(ceiling (F.S.metric t) (T-t) - ε) : EReal) < muSmooth (F.S.metric t) (T-t)) :
    Classification F J := by
  by_contra hf
  obtain ⟨b,hb,ε,hε,hgap⟩ := hn.entropy_gap h hd hf
  obtain ⟨t,ht,hm⟩ := he b hb ε hε
  exact hm.not_ge (hgap t ht)

end AncientKRF
end
