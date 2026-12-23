import FullKRF.MotionExpansion

/-! # Upgrading a local mixed finite difference estimate by compactness -/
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


/-- A neighborhood of a zero set in a compact space contains a full sublevel. -/
theorem sublevel {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (d : P → ℝ) (hd : Continuous d) (hn : ∀ p, 0 ≤ d p) (A : P → Prop)
    (ha : ∀ p, d p = 0 → ∀ᶠ q in 𝓝 p, A q) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, d p ≤ r → A p := by
  let U := interior {p | A p}
  by_cases h : (Uᶜ : Set P).Nonempty
  · obtain ⟨p,hp,hmin⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMinOn h hd.continuousOn
    have he : 0 < d p := (hn p).lt_of_ne (fun hz => hp (mem_interior_iff_mem_nhds.mpr
      (ha p hz.symm)))
    refine ⟨d p / 2,half_pos he,fun q hq => ?_⟩
    by_contra ha'
    have hm : d p ≤ d q := hmin (show q ∈ Uᶜ from fun hh => ha' (interior_subset hh))
    linarith
  · exact ⟨1,zero_lt_one,fun p _ => interior_subset
      (show p ∈ U from by by_contra hp; exact h ⟨p,hp⟩)⟩

variable [CompactSpace X]

theorem uniform_mixed {K : X → X → ℝ} (hc : Continuous (fun p : X × X => K p.1 p.2))
    {ε : ℝ} (hε : 0 < ε)
    (hl : ∀ x y, ∀ᶠ p : (X × X) × X × X in 𝓝 ((x,x),y,y),
      |(K p.1.1 p.2.2 - K p.1.1 p.2.1) - (K p.1.2 p.2.2 - K p.1.2 p.2.1)| ≤ ε * dist p.2.2 p.2.1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z y w, dist x z ≤ δ →
      |(K x w - K x y) - (K z w - K z y)| ≤ ε * dist w y := by
  let A := fun p : (X × X) × X × X =>
    |(K p.1.1 p.2.2 - K p.1.1 p.2.1) - (K p.1.2 p.2.2 - K p.1.2 p.2.1)| ≤ ε * dist p.2.2 p.2.1
  suffices ∃ δ : ℝ, 0 < δ ∧ ∀ p : (X × X) × X × X, dist p.1.1 p.1.2 ≤ δ → A p by
    obtain ⟨d,hd,h⟩ := this
    exact ⟨d,hd,fun x z y w => h ((x,z),y,w)⟩
  apply sublevel _ (by fun_prop) (fun _ => dist_nonneg)
  rintro ⟨⟨x,z⟩,y,w⟩ h
  have he : x = z := dist_eq_zero.mp h
  subst z
  by_cases hy : w = y
  · subst w
    exact hl x y
  have h₁ : Continuous (@Prod.fst (X × X) (X × X)) := continuous_fst
  have h₂ : Continuous (@Prod.snd (X × X) (X × X)) := continuous_snd
  have h₃ := ((hc.comp (h₁.fst.prodMk h₂.snd)).sub (hc.comp (h₁.fst.prodMk h₂.fst))).sub
    ((hc.comp (h₁.snd.prodMk h₂.snd)).sub (hc.comp (h₁.snd.prodMk h₂.fst)))
  have h₄ : Continuous (fun p : (X × X) × X × X => ε * dist p.2.2 p.2.1) := by fun_prop
  have hi := (isOpen_lt h₃.abs h₄).mem_nhds (x := ((x,x),y,w))
  exact (eventually_mem_set.mpr (hi (by simpa using mul_pos hε (dist_pos.mpr hy)))).mono
    (fun _ hp => le_of_lt hp)

end Motion

end Conjugacy

end Paper
end AncientKRF
end
