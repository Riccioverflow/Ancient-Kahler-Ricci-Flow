import KRFRank.SpeedCeiling

/-! # Unequal saddle speeds force uniformity of the slow endpoint weights -/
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
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}

def SingleSlow (G : SmoothRiemannianMetric I₁ M) (x : M) (r : ℝ) : Prop :=
  ∃ t, ∀ w c, G.inner x w w = 1 → Weight G x w c → c ≠ r → c = t

theorem RankFourPoint.single_slow (S : RankFourPoint H x a b) (hn : a ≠ -b) :
    SingleSlow G p r ∨ SingleSlow G q (-r) := by
  obtain ⟨hd,he,_⟩ := H.simple_fast S.critical S.lower S.upper S.rank
  rcases hn.lt_or_gt with hv|hv
  · have hl : Real.cos (a*(2*Real.pi/|b|)) ≠ 1 := by
      intro hh
      have hh' := speed_bound (abs_pos.mpr S.neg.ne) S.pos.ne' hh
      rw [abs_of_neg S.neg,abs_of_pos S.pos] at hh'
      exact hv.not_ge hh'
    have hs : ReturnSign G x (2*Real.pi/|b|) (-1) := by
      intro w c hw hc hc'
      rw [neg_one_mul,neg_nonneg]
      rcases S.spectrum w c hw hc with e|e|e
      · exact (hl (by rwa [e] at hc')).elim
      · exact e.trans_le S.neg.le
      exact e.le
    refine .inl ⟨-b,?_⟩
    intro w c hu hw hn
    have hlt := (abs_le.mp (H.bound p w c (unit_nonzero hu) hw)).2.lt_of_ne hn
    have h₀ := (hw.endpoint_signs hu h.soliton h.kahler H.lower).1 (fun y => (H.range y).1)
    have hp := h₀.lt_of_ne (fun e => unit_nonzero hu (weight_zero_of_rank hd w (by rwa [e])))
    have hret := (S.lower_cap hl w c hu hw hlt hp).1
    have h₁ := speed_bound (abs_pos.mpr S.neg.ne) hp.ne' hret
    have h₂ := hs.speed_ceiling h (abs_pos.mpr S.neg.ne) S.critical H.lower S.bottom
      (by simpa using S.lower) (r := |b|) (by
        intro u d hu' hw' hh
        rw [neg_one_mul,neg_pos] at hh
        rcases S.spectrum u d hu' hw' with e|e|e
        · linarith only [hh,e,S.pos]
        · rw [e]
        linarith only [e,hh]) (unit_nonzero hu) hw (by simpa using hp) hret
    rw [abs_of_neg S.neg,abs_of_pos hp] at h₁ h₂
    exact le_antisymm h₂ h₁
  have hl : Real.cos (b*(2*Real.pi/|a|)) ≠ 1 := by
    intro hh
    have hh' := speed_bound (abs_pos.mpr S.pos.ne') S.neg.ne hh
    rw [abs_of_neg S.neg,abs_of_pos S.pos] at hh'
    exact hv.not_ge hh'
  have hs : ReturnSign G x (2*Real.pi/|a|) 1 := by
    intro w c hw hc hc'
    rw [one_mul]
    rcases S.spectrum w c hw hc with e|e|e
    · exact S.pos.le.trans_eq e.symm
    · exact (hl (by rwa [e] at hc')).elim
    exact e.ge
  refine .inr ⟨-a,?_⟩
  intro w c hu hw hn
  have hlt := (abs_le.mp (H.bound q w c (unit_nonzero hu) hw)).1.lt_of_ne hn.symm
  have h₀ := (hw.endpoint_signs hu h.soliton h.kahler H.upper).2 (fun y => (H.range y).2)
  have hp := h₀.lt_of_ne (fun e => unit_nonzero hu (weight_zero_of_rank he w (by rwa [← e])))
  have hret := (S.upper_cap hl w c hu hw hlt hp).1
  have h₁ := speed_bound (abs_pos.mpr S.pos.ne') hp.ne hret
  have h₂ := hs.speed_ceiling h (abs_pos.mpr S.pos.ne') S.critical H.upper S.top
    (by simpa using S.upper) (r := |a|) (by
      intro u d hu' hw' hh
      rw [one_mul] at hh
      rcases S.spectrum u d hu' hw' with e|e|e
      · rw [e]
      · linarith only [hh,e,S.neg]
      linarith only [e,hh]) (unit_nonzero hu) hw (by simpa using hp) hret
  rw [abs_of_neg hp,abs_of_pos S.pos] at h₁ h₂
  linarith only [h₁,h₂]

theorem RankFourPoint.uniform_of_one (S : RankFourPoint H x a b)
    (hu : SingleSlow G p r ∨ SingleSlow G q (-r)) :
    ∃ s, 0 < s ∧ s < r ∧ Module.finrank ℝ (weightSpace G p s) + 2 = n ∧
      Module.finrank ℝ (weightSpace G q (s-r)) + 2 = n := by
  obtain ⟨hd,he,hr,hr',_⟩ := H.simple_fast S.critical S.lower S.upper S.rank
  obtain ⟨s,hs,hs',⟨u,hu₁,hu₂⟩,⟨v,hv₁,hv₂⟩⟩ := H.mixed
  have h₀ (w c) (h₁ : G.inner p w w = 1) (h₂ : Weight G p w c) (hn : c ≠ r) :
      0 < c ∧ c < r := by
    have hpos := (h₂.endpoint_signs h₁ h.soliton h.kahler H.lower).1 (fun y => (H.range y).1)
    exact ⟨hpos.lt_of_ne (fun e => unit_nonzero h₁ (weight_zero_of_rank hd w (by rwa [e]))),
      (abs_le.mp (H.bound p w c (unit_nonzero h₁) h₂)).2.lt_of_ne hn⟩
  have h₀' (w c) (h₁ : G.inner q w w = 1) (h₂ : Weight G q w c) (hn : c ≠ -r) :
      c < 0 ∧ -r < c := by
    have hneg := (h₂.endpoint_signs h₁ h.soliton h.kahler H.upper).2 (fun y => (H.range y).2)
    exact ⟨hneg.lt_of_ne (fun e => unit_nonzero h₁ (weight_zero_of_rank he w (by rwa [← e]))),
      (abs_le.mp (H.bound q w c (unit_nonzero h₁) h₂)).1.lt_of_ne hn.symm⟩
  have hl (w c) (h₁ : G.inner p w w = 1) (h₂ : Weight G p w c) (hn : c ≠ r) :
      c = s := by
    rcases hu with ⟨_,ha⟩|⟨_,ha⟩
    · exact (ha w c h₁ h₂ hn).trans (ha u s hu₁ hu₂ hs'.ne).symm
    obtain ⟨hp,hp'⟩ := h₀ _ _ h₁ h₂ hn
    obtain ⟨w',h₃,h₄⟩ := H.complement h₁ h₂ hp hp'
    have h₅ := (ha w' _ h₃ h₄ (by linarith only [hp])).trans
        (ha v _ hv₁ hv₂ (by linarith only [hs])).symm
    linarith only [h₅]
  refine ⟨s,hs,hs',h.other_rank hr hs'.ne hl,h.other_rank hr' (by linarith only [hs]) ?_⟩
  intro w c h₁ h₂ hn
  obtain ⟨hp,hp'⟩ := h₀' _ _ h₁ h₂ hn
  obtain ⟨w',h₃,h₄⟩ := H.reverse_complement h₁ h₂ hp hp'
  linarith only [hl w' _ h₃ h₄ (by linarith only [hp])]


end Soliton
end AncientKRF
end
