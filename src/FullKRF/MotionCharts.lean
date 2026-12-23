import FullKRF.MotionStrict
import FullKRF.MotionMixed

/-! # Transferring the mixed estimate from coordinates -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Metric
variable {X : Type*} [MetricSpace X]


open scoped ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chart_mixed {x y : X} (K : X → X → ℝ)
    {φ ψ : X → E} (f g : E → X)
    (hφ : ContinuousAt φ x) (hψ : ContinuousAt ψ y)
    (hf : ∀ᶠ a in 𝓝 x, f (φ a) = a) (hg : ∀ᶠ b in 𝓝 y, g (ψ b) = b)
    (hl : ∃ L : ℝ≥0, ∃ s ∈ 𝓝 y, LipschitzOnWith L ψ s)
    (hs : ContDiffAt ℝ ∞ (fun p : E × E => K (f p.1) (g p.2)) (φ x,ψ y))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : (X × X) × X × X in 𝓝 ((x,x),y,y),
      |(K p.1.1 p.2.2 - K p.1.1 p.2.1) - (K p.1.2 p.2.2 - K p.1.2 p.2.1)| ≤
        ε * dist p.2.2 p.2.1 := by
  obtain ⟨L,s,hs',hL⟩ := hl
  have h := strict_mixed hs (show 0 < ε / (L+1:ℝ) by positivity)
  let p := ((x,x),y,y)
  have ha : Tendsto (fun q : (X × X) × X × X => q.1.1) (𝓝 p) (𝓝 x) :=
    continuousAt_fst.fst
  have hb : Tendsto (fun q : (X × X) × X × X => q.1.2) (𝓝 p) (𝓝 x) :=
    continuousAt_fst.snd
  have hc : Tendsto (fun q : (X × X) × X × X => q.2.1) (𝓝 p) (𝓝 y) :=
    continuousAt_snd.fst
  have hd : Tendsto (fun q : (X × X) × X × X => q.2.2) (𝓝 p) (𝓝 y) :=
    continuousAt_snd.snd
  have ht := ((hφ.tendsto.comp ha).prodMk_nhds (hφ.tendsto.comp hb)).prodMk_nhds
    ((hψ.tendsto.comp hc).prodMk_nhds (hψ.tendsto.comp hd))
  filter_upwards [ht.eventually h,ha.eventually hf,hb.eventually hf,hc.eventually hg,
    hd.eventually hg,hc hs',hd hs'] with q hq h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Function.comp_apply,h₁,h₂,h₃,h₄] at hq
  refine hq.trans ?_
  have he := (hL.dist_le_mul _ h₆ _ h₅).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ε / (L+1:ℝ))).trans_eq
    (by field_simp)

end Motion

end Conjugacy

end Paper
end AncientKRF
end
