import KRFRank.NormalizedEntropy
import KRFRank.EntropyLower

/-! # Asymptotic Ricci pinching forces spatially constant scalar curvature -/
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
open TwoPlanes Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Topology
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel


open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
open EntropyRigidity
variable {g : SmoothRiemannianMetric (𝓡 n) M} {t T : ℝ}

local notation "Fn" => C^∞⟮𝓡 n,M;ℝ⟯

open DifferentialGeometry.Geometry.Operator
variable [CompactSpace M]

open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.RicciFlow.Entropy

namespace TwoPlanes.NormalizedMean

variable [NeZero n]

theorem mu_lower (hn : NormalizedMean F T) {p : ℝ} (ht : t ≤ 0) (hp : 0 < p)
    (hr : ∀ x v, p/(2*(T-t)) * (F.S.metric t).inner x v v ≤
      ricciTensor (F.S.metric t) x v v) :
    (↑(ceiling (F.S.metric t) (T-t) + (n:ℝ)/2 * Real.log p) : EReal)
      ≤ muSmooth (F.S.metric t) (T-t) := by
  have hτ : 0 < T-t := sub_pos.mpr (ht.trans_lt hn.1)
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hb := EntropyRigidity.mu_lower (show 0 < p/(2*(T-t)) by positivity) hτ hr
  rw [hn.2 t ht,mul_div_cancel₀ _ hτ.ne',
    show 2*(T-t)*(p/(2*(T-t))) = p by field_simp,finrank_euclideanSpace_fin] at hb
  refine le_trans (le_of_eq ?_) hb
  congr 1
  ring

theorem entropy_gap (hn : NormalizedMean F T) (ht : t < 0)
    (hf : ¬ ∀ x y, metricScalarAt (F.S.metric t) x = metricScalarAt (F.S.metric t) y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s ≤ t,
      muSmooth (F.S.metric s) (T-s) ≤ (↑(ceiling (F.S.metric s) (T-s) - ε) : EReal) := by
  have he := mu_lt_ceiling (sub_pos.mpr (ht.trans hn.1)) hf
  rw [hn.ceiling_constant ht.le] at he
  obtain ⟨a,h₁,h₂⟩ := EReal.exists_between_coe_real he
  refine ⟨_,sub_pos.mpr (EReal.coe_lt_coe_iff.mp h₂),fun s hs => ?_⟩
  rw [hn.ceiling_constant (hs.trans ht.le),sub_sub_cancel]
  exact (F.mu_mono (NeZero.pos n) hn.1 hs ht).trans h₁.le

/-- The lower bounds only need to hold on a sequence of slices escaping to the past. -/
theorem scalar_constant (hn : NormalizedMean F T)
    (hr : ∀ p : ℝ, 0 < p → p < 1 → ∀ b : ℝ, b < 0 → ∃ t ≤ b, ∀ x v,
      p/(2*(-t)) * (F.S.metric t).inner x v v ≤ ricciTensor (F.S.metric t) x v v)
    {b : ℝ} (hb : b < 0) : ∀ x y, metricScalarAt (F.S.metric b) x = metricScalarAt (F.S.metric b) y := by
  by_contra hf
  obtain ⟨ε,hε,hgap⟩ := hn.entropy_gap hb hf
  have hd : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  let p := Real.exp (-ε/n)
  have hp := Real.exp_pos (-ε/n)
  have hp' : p < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hε) hd)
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
  have hh := EReal.coe_le_coe_iff.mp ((hn.mu_lower ht'.le hp he).trans (hgap t ht))
  rw [Real.log_exp,show (n:ℝ)/2 * (-ε/n) = -ε/2 by field_simp] at hh
  linarith only [hh,hε]

end TwoPlanes.NormalizedMean
end AncientKRF
end
