import KRFRank.LineDerivatives
import KRFRank.LocalDescent

/-! # A regular direction or a negative Hessian direction gives descending segments -/
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace AncientKRF.Soliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {x v : E} {s b : ℝ}

theorem short_segments {P : E → Prop} (hp : ∀ᶠ u in 𝓝 (0:E), P u) (v : E) :
    ∃ b > (0:ℝ), ∀ᶠ u in 𝓝 (0:E), ∀ t ∈ Icc (0:ℝ) b,
      P (u + t • v) ∧ P (u + t • (-v)) := by
  have hd (w : E) : Tendsto (fun p : E × ℝ => p.1 + p.2 • w)
      (𝓝 (0,0)) (𝓝 (0:E)) := by
    have hc : Continuous (fun p : E × ℝ => p.1 + p.2 • w) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    simpa only [zero_smul,add_zero] using (hc.continuousAt (x := (0,0))).tendsto
  obtain ⟨U,hU,V,hV,hs⟩ := mem_nhds_prod_iff.mp
    (((hd v).eventually hp).and ((hd (-v)).eventually hp))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [hU] with u hu
  intro t ht
  have ht' : t ∈ V := hsub (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hδ))
  exact hs (show (u,t) ∈ U ×ˢ V from ⟨hu,ht'⟩)

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {e : E → X}

theorem smooth_slides (hc : ∀ t ∈ Icc 0 b, ContinuousAt e (x + t • v))
    (hd : ∀ t ∈ Icc 0 b, ContDiffAt ℝ 2 (f ∘ e) (x + t • v))
    (hn : (∀ t ∈ Icc 0 b, fderiv ℝ (f ∘ e) (x + t • v) v < 0) ∨
      (fderiv ℝ (f ∘ e) x v ≤ 0 ∧ ∀ t ∈ Icc 0 b, quadDeriv (f ∘ e) (x + t • v) v < 0)) :
    Slides f e x v b := by
  refine ⟨hc,fun t ht => line_decrease ht.1 (fun s hs => hd s ⟨hs.1,hs.2.trans ht.2⟩) ?_⟩
  exact hn.imp (fun h s hs => h s ⟨hs.1,hs.2.trans ht.2⟩)
    (fun h => ⟨h.1,fun s hs => h.2 s ⟨hs.1,hs.2.trans ht.2⟩⟩)

theorem slides_regular (hc : ∀ᶠ u in 𝓝 (0:E), ContinuousAt e u)
    (hd : ContDiffAt ℝ 2 (f ∘ e) 0) (hv : fderiv ℝ (f ∘ e) 0 v < 0) :
    ∃ b > (0:ℝ), ∀ᶠ u in 𝓝 (0:E), Slides f e u v b := by
  have hh : ContinuousAt (fun u => fderiv ℝ (f ∘ e) u v) 0 :=
    (hd.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  obtain ⟨b,hb,he⟩ := short_segments
    (hc.and ((hd.eventually (by simp)).and (hh.eventually (Iio_mem_nhds hv)))) v
  refine ⟨b,hb,?_⟩
  filter_upwards [he] with u hu
  exact smooth_slides (fun t ht => (hu t ht).1.1) (fun t ht => (hu t ht).1.2.1)
    (Or.inl fun t ht => (hu t ht).1.2.2)

theorem slides_negative (hc : ∀ᶠ u in 𝓝 (0:E), ContinuousAt e u)
    (hd : ContDiffAt ℝ 2 (f ∘ e) 0) (hv : quadDeriv (f ∘ e) 0 v < 0) :
    ∃ b > (0:ℝ), (∀ᶠ u in 𝓝 (0:E), Slides f e u v b ∨ Slides f e u (-v) b) ∧
      (fderiv ℝ (f ∘ e) 0 v = 0 → Slides f e 0 v b ∧ Slides f e 0 (-v) b) := by
  have hh : ContinuousAt (fun u => quadDeriv (f ∘ e) u v) 0 :=
    ((quadDeriv_continuous hd).clm_apply continuousAt_const).clm_apply continuousAt_const
  obtain ⟨b,hb,he⟩ := short_segments
    (hc.and ((hd.eventually (by simp)).and (hh.eventually (Iio_mem_nhds hv)))) v
  have h : ∀ᶠ u in 𝓝 (0:E), (fderiv ℝ (f ∘ e) u v ≤ 0 → Slides f e u v b) ∧
      (0 ≤ fderiv ℝ (f ∘ e) u v → Slides f e u (-v) b) := by
    filter_upwards [he] with u hu
    constructor
    · exact fun hn => smooth_slides (fun t ht => (hu t ht).1.1)
        (fun t ht => (hu t ht).1.2.1) (Or.inr ⟨hn,fun t ht => (hu t ht).1.2.2⟩)
    intro hn
    refine smooth_slides (fun t ht => (hu t ht).2.1)
      (fun t ht => (hu t ht).2.2.1) (Or.inr ⟨by rwa [map_neg,neg_nonpos],fun t ht => ?_⟩)
    have hneg : quadDeriv (f ∘ e) (u + t • (-v)) v < 0 := (hu t ht).2.2.2
    simpa only [quadDeriv,map_neg,neg_apply,neg_neg] using hneg
  refine ⟨b,hb,?_,fun h₀ => ⟨h.self_of_nhds.1 h₀.le,h.self_of_nhds.2 h₀.ge⟩⟩
  exact h.mono fun u hu => (le_total _ _).imp hu.1 hu.2

end AncientKRF.Soliton
end
