import KRFRank.CommonSlow

/-! # A rank-four Hessian in complex dimension three has opposite nonzero weights -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}
variable {x y : M} {a b t : ℝ} {H : FastSlice h p q r}

theorem RankFourPoint.no_single_six (D : RankFourPoint H x a b) (hn : n = 6)
    (hu : SingleSlow G p r ∨ SingleSlow G q (-r)) : False := by
  classical
  have hb (y) (hy : y ∈ criticalLevel G f (f x)) :
      Module.finrank ℝ (weightSpace G y 0) ≤ 2 :=
    (H.nullity_at_six hn hy.1).elim (fun h => h.trans_le (by decide)) (fun h => h.1.le)
  have hi (y) (hy : gradFun G f y = 0) (hne : f y ≠ f x) := D.six_isolated hn hy hne
  obtain ⟨S,hS,h₄⟩ := H.power_sum (m := 2) hn (by decide) (f x) hb hi
  have hp := (hS p).mpr ⟨H.lower,D.lower.ne⟩
  have hq := (hS q).mpr ⟨H.upper,D.upper.ne'⟩
  have hpq : p ≠ q := fun e => H.gap.ne (congrArg f e)
  obtain ⟨h₀,h₁⟩ := D.ends_cancel hn hu
  change ∑ y ∈ S, (f x-f y)^2 / coeff G y 3 = 0 at h₄
  rw [sum_two hp hq hpq,h₀,h₁,add_neg_cancel,zero_add] at h₄
  let Y := (S.erase p).erase q
  have hY : Y.Nonempty := by
    obtain ⟨y,hy,hy₁,hy₂,hne⟩ := H.not_three D.critical D.lower D.upper
    refine ⟨y,Finset.mem_erase.mpr ⟨fun e => hy₂.ne (congrArg f e),Finset.mem_erase.mpr
      ⟨fun e => hy₁.ne (congrArg f e.symm),(hS y).mpr ⟨hy,hne⟩⟩⟩⟩
  obtain ⟨_,_,_,h₃,h₅⟩ := D.paired_ends hn.ge hu
  obtain ⟨s,hs⟩ : ∃ s, ∀ y, gradFun G f y = 0 → f p < f y → f y < f q →
      Module.finrank ℝ (weightSpace G y 0) = 0 → 0 < s * coeff G y 3 := by
    rcases D.common_slow hn with ht|ht
    · have ht' := neg_pos.mpr D.neg
      refine ⟨-b,fun y hy hy₁ hy₂ => H.least_sign hn (U := q)
        (fun z => mul_le_mul_of_nonneg_left (H.range z).1 ht'.le) h₃ ht hy
        (mul_lt_mul_of_pos_left hy₁ ht') (mul_lt_mul_of_pos_left hy₂ ht')⟩
    have ht' := neg_neg_of_pos D.pos
    exact ⟨-a,fun y hy hy₁ hy₂ => H.least_sign hn (U := p)
      (fun z => mul_le_mul_of_nonpos_left (H.range z).2 ht'.le) h₅ ht hy
      (mul_lt_mul_of_neg_left hy₂ ht') (mul_lt_mul_of_neg_left hy₁ ht')⟩
  have hg : 0 < s * ∑ y ∈ Y, (f x-f y)^2 / coeff G y 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_pos ?_ hY
    intro y hy
    obtain ⟨hy₂,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy₁,hy⟩ := Finset.mem_erase.mp hy
    obtain ⟨hy,hne⟩ := (hS y).mp hy
    obtain ⟨hz,hz'⟩ := H.nullity_six hn
    have hl := (H.range y).1.lt_of_ne (fun e =>
      hy₁ (H.isolated_extreme (.inl fun z => (H.range z).1) hz e.symm))
    have hh := (H.range y).2.lt_of_ne (fun e =>
      hy₂ (H.isolated_extreme (.inr fun z => (H.range z).2) hz' e))
    have hp' := hs y hy hl hh (hi y hy hne)
    have hc := right_ne_zero_of_mul hp'.ne'
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (coeff G y 3))
    rw [zero_mul]
    convert mul_pos hp' (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) using 1
    field_simp
  unfold Y at hg
  rw [h₄,mul_zero] at hg
  exact lt_irrefl _ hg

theorem RankFourPoint.equal_six (D : RankFourPoint H x a b) (hn : n = 6) : a = -b :=
  Classical.byContradiction fun hne => D.no_single_six hn (D.single_slow hne)


end Soliton
end AncientKRF
end
