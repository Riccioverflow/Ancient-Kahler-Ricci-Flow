import KRFRank.EntropyGap
import KRFRank.EntropyLower

/-! # Classification from asymptotic Einstein lower bounds in real dimension four -/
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


theorem TwoPlanes.NormalizedSurface.mu_lower (hn : NormalizedSurface F J T)
    (h : F.KappaSolution J κ) (hd : n = 4) {t p : ℝ} (ht : t ≤ 0) (hp : 0 < p)
    (hr : ∀ x v, p/(2*(T-t)) * (F.S.metric t).inner x v v ≤
      ricciTensor (F.S.metric t) x v v) :
    (↑(ceiling (F.S.metric t) (T-t) + 2 * Real.log p) : EReal)
      ≤ muSmooth (F.S.metric t) (T-t) := by
  have hτ : 0 < T-t := sub_pos.mpr (ht.trans_lt hn.1)
  have hn' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by omega⟩
  have hb := EntropyRigidity.mu_lower (show 0 < p/(2*(T-t)) by positivity) hτ hr
  rw [hn.mean h.kahler hd ht,show (T-t)*(2/(T-t)) = 2 by field_simp,
    show 2*(T-t)*(p/(2*(T-t))) = p by field_simp,hn'] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1
  push_cast
  ring

/-- It suffices that, arbitrarily far in the past, the rescaled Ricci tensor
approaches the Einstein constant of the shrinker from below, uniformly in space. -/
theorem AncientFlow.KappaSolution.theorem_3_3_of_asymptotic_ricci_four
    (h : F.KappaSolution J κ) (hd : n = 4)
    (hr : ∀ p : ℝ, 0 < p → p < 1 → ∀ b : ℝ, b < 0 → ∃ t ≤ b, ∀ x v,
      p/(2*(-t)) * (F.S.metric t).inner x v v ≤ ricciTensor (F.S.metric t) x v v) :
    Classification F J := by
  by_cases hz : ricciDiscriminant (F.S.metric 0) = 0
  swap
  · exact h.theorem_3_3_of_discriminant_four hd le_rfl hz
  obtain ⟨T,hn⟩ := h.normalized_four hd hz
  apply hn.classification_of_entropy h hd
  intro b hb ε hε
  let p := Real.exp (-ε/4)
  have hp := Real.exp_pos (-ε/4)
  have hp' : p < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨t,ht,hb'⟩ := hr p hp hp' b hb
  have ht' := ht.trans_lt hb
  have he : ∀ x v, p/(2*(T-t)) * (F.S.metric t).inner x v v ≤
      ricciTensor (F.S.metric t) x v v := by
    intro x v
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (hb' x v)
    · exact div_le_div_of_nonneg_left hp.le (by linarith) (by linarith [hn.1])
    by_cases hv : v = 0
    · simp [hv]
    exact ((F.S.metric t).pos x _ hv).le
  refine ⟨t,ht,lt_of_lt_of_le ?_ (hn.mu_lower h hd ht'.le hp he)⟩
  rw [EReal.coe_lt_coe_iff,Real.log_exp]
  linarith

end AncientKRF
end
