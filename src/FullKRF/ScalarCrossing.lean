import FullKRF.PointedCloseness

/-! # Extraction of a connected band between the two stopping levels -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {m l : ℕ} {a α e x y u v A V R S t : ℝ}

theorem crossing_interval {f : ℝ → ℝ} (hf : Continuous f) (h : x ≤ y)
    (h₀ : y ≤ f 0) (h₁ : f 1 ≤ x) :
    ∃ a b, a ≤ b ∧ f a = y ∧ f b = x ∧ MapsTo f (Icc a b) (Icc x y) := by
  have hu : (Icc 0 1 ∩ f ⁻¹' {x}).Nonempty := by
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
      (show x ∈ Icc (f 1) (f 0) from ⟨h₁,h.trans h₀⟩)
    exact ⟨z,hz,he⟩
  obtain ⟨b,hb⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hf)).exists_isLeast hu
  have hbx : f b = x := hb.1.2
  have hv : (Icc 0 b ∩ f ⁻¹' {y}).Nonempty := by
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hb.1.1.1 hf.continuousOn
      (show y ∈ Icc (f b) (f 0) from ⟨hbx.le.trans h,h₀⟩)
    exact ⟨z,hz,he⟩
  obtain ⟨a,ha⟩ := (isCompact_Icc.inter_right (isClosed_singleton.preimage hf)).exists_isGreatest hv
  refine ⟨a,b,ha.1.1.2,ha.1.2,hbx,?_⟩
  intro t ht
  have ht₀ : 0 ≤ t := ha.1.1.1.trans ht.1
  constructor
  · by_contra! hx
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' ht₀ hf.continuousOn
      (show x ∈ Icc (f t) (f 0) from ⟨hx.le,h.trans h₀⟩)
    have hzb := hb.2 (show z ∈ Icc 0 1 ∩ f ⁻¹' {x} from
      ⟨⟨hz.1,hz.2.trans (ht.2.trans hb.1.1.2)⟩,he⟩)
    exact hx.ne ((congrArg f (le_antisymm (ht.2.trans hzb) hz.2)).trans he)
  · by_contra! hy
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc' ht.2 hf.continuousOn
      (show y ∈ Icc (f b) (f t) from ⟨hbx.le.trans h,hy.le⟩)
    have hza := ha.2 (show z ∈ Icc 0 b ∩ f ⁻¹' {y} from ⟨⟨ht₀.trans hz.1,hz.2⟩,he⟩)
    exact hy.ne (he.symm.trans (congrArg f (le_antisymm (hza.trans ht.1) hz.1)))

theorem crossing_set {T : Type*} [TopologicalSpace T] [PathConnectedSpace T]
    {f : T → ℝ} (hf : Continuous f) (h : x ≤ y)
    {p q : T} (hp : y ≤ f p) (hq : f q ≤ x) :
    ∃ (s : Set T), IsPreconnected s ∧ MapsTo f s (Icc x y) ∧ y ∈ f '' s ∧ x ∈ f '' s := by
  let γ := PathConnectedSpace.somePath p q
  obtain ⟨a,b,hab,ha,hb,ht⟩ :=
    crossing_interval (hf.comp γ.continuous_extend) h (by simpa using hp) (by simpa using hq)
  exact ⟨γ.extend '' Icc a b,isPreconnected_Icc.image _ γ.continuous_extend.continuousOn,
    by rintro _ ⟨z,hz,rfl⟩; exact ht hz,⟨_,⟨a,left_mem_Icc.mpr hab,rfl⟩,ha⟩,
    ⟨_,⟨b,right_mem_Icc.mpr hab,rfl⟩,hb⟩⟩

end Paper
end AncientKRF
end
