import FullKRF.DualPeak

/-! # Horizontal contact for an elliptic equation preserving a cone -/
noncomputable section
open Set Filter Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 520000
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "D" => X →L[ℝ] ℝ

namespace DualSlice
variable {L : Set (X →L[ℝ] ℝ)} {S T : X} {p : X →L[ℝ] ℝ}

variable {Z : Type*} [TopologicalSpace Z] {K : Set Z} {R : Z → X} {a g j : Z → ℝ}
    {z : Z} {f : (X →L[ℝ] ℝ) → ℝ} {U : (X →L[ℝ] ℝ) → X} {F : X → X}

def Horizontal (K : Set Z) (R : Z → X) (a g j : Z → ℝ) (F : X → X) (L : Set D) (S : X)
    (f : D → ℝ) : Prop :=
  ∀ k : ℝ, 1 ≤ k → ∀ H : ℝ, ∀ w ∈ K, ∀ q ∈ base L S,
    (∀ u ∈ K, q (R w) - bump k H (a w + f q) ≤ q (R u) - bump k H (a u + f q)) →
    speed k H (a w + f q) * (k * g w + j w) ≤ -q (F (R w))

theorem UnitPoint.horizontal [FiniteDimensional ℝ X] (h : UnitPoint L S)
    (hF : ContDiff ℝ 1 F) (hi : Inward L S F)
    (hK : IsCompact K) (hr : Continuous R) (hn : ∀ w ∈ K, cone L (R w))
    (ha : Continuous a) (hg : Continuous g) (hj : Continuous j) (hs : ∀ w ∈ K, 0 ≤ g w)
    (hf : Continuous f) (hu : Continuous U) (hd : Variation L S f U)
    (hh : Horizontal K R a g j F L S f)
    (hz : z ∈ K) (hp : p ∈ base L S) (h₀ : p (R z) = 0) :
    ∃ w ∈ K, ∃ q ∈ base L S, q (R w) = 0 ∧ a z + f p ≤ a w + f q ∧ g w = 0 := by
  let P := K ×ˢ base L S
  let E (x : Z × D) := x.2 (R x.1)
  let A (x : Z × D) := a x.1 + f x.2
  have he : Continuous E := by unfold E; fun_prop
  have hA : Continuous A := by unfold A; fun_prop
  have hc : IsCompact P := hK.prod h.compact
  have hE (x) (hx : x ∈ P) : 0 ≤ E x := hx.2.2 _ (hn _ hx.1)
  obtain ⟨H,hH⟩ := hc.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hr.continuousOn
  obtain ⟨J,hJ⟩ := hK.exists_bound_of_continuousOn hj.continuousOn
  obtain ⟨N,hN⟩ := h.compact.exists_bound_of_continuousOn hu.continuousOn
  let M := max B N
  have h₁ (w) (hw : w ∈ K) : ‖R w‖ ≤ M := (hB w hw).trans (le_max_left _ _)
  obtain ⟨C,hC⟩ := h.estimate hF hi ((norm_nonneg _).trans (h₁ z hz))
  have hb (x) (hx : x ∈ P) : A x ≤ H :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hH x hx)
  have hk (k : ℝ) (hk : 1 ≤ k) (x : Z × D) (hx : x ∈ P)
      (hm : ∀ y ∈ P, E x - bump k H (A x) ≤ E y - bump k H (A y)) :
      k * g x.1 ≤ C+J := by
    have hk' := zero_lt_one.trans_le hk
    let r := speed k H (A x)
    have hr₀ : x.2 (R x.1) ≤ r := by
      have hl := hm (z,p) ⟨hz,hp⟩
      have ht : E (z,p) = 0 := h₀
      have hpos : 0 ≤ bump k H (A (z,p)) := div_nonneg (speed_pos _ _ _).le hk'.le
      change E x ≤ speed k H (A x)
      linarith only [hl,ht,hpos,bump_le hk H (A x)]
    have hv := hC (R x.1) (hn _ hx.1) (h₁ _ hx.1) x.2 hx.2 r hr₀
      (speed_le hk'.le (hb x hx)) (U x.2) ((hN x.2 hx.2).trans (le_max_right _ _))
      (hd.contact (H := H) (a := a x.1) hx.2 hk' (fun q hq => hm (x.1,q) ⟨hx.1,hq⟩))
    have hd' := hh k hk H x.1 hx.1 x.2 hx.2 (fun w hw => hm (w,x.2) ⟨hw,hx.2⟩)
    have hl : k * g x.1 + j x.1 ≤ C := by
      apply le_of_mul_le_mul_left _ (show 0 < r from speed_pos _ _ _)
      rw [mul_comm r C]
      exact hd'.trans hv
    have ht := hJ x.1 hx.1
    rw [Real.norm_eq_abs,abs_le] at ht
    linarith only [hl,ht.1]
  obtain ⟨⟨w,q⟩,hw,hw₀,hle,hwg⟩ := peak hc he.continuousOn hA
    (hg.comp continuous_fst).continuousOn hb hE (fun _ hx => hs _ hx.1)
    (show (z,p) ∈ P from ⟨hz,hp⟩) (show E (z,p) = 0 from h₀) hk
  exact ⟨w,hw.1,q,hw.2,hw₀,hle,hwg⟩

end DualSlice

end Paper
end AncientKRF
end
