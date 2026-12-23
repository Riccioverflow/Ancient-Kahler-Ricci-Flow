import KRFRank.UniformEscape
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp

/-! # A local minimum after a second finite penalty -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]


/-- Use a finite time large enough to expel every point of the compact bad set.
The cost bounds only need to hold on the chosen compact neighborhood. -/
theorem free_minimum {K S : Set X} (hK : IsCompact K)
    {F : X → ℝ} (hf : ContinuousOn F K)
    (u p : ℕ → X → ℝ) (hu : ∀ n, Continuous (u n))
    (hp : ∀ n, Continuous (p n)) (hmono : ∀ x, Monotone (fun n => u n x))
    {B r δ : ℝ} (hr : 0 < r) (hrB : r * B ≤ 1) (hd : 0 < δ)
    (h₀ : ∀ x ∈ K, ∀ n, -B ≤ p n x)
    (h₁ : ∀ x ∈ K, ∀ n, -B + u n x ≤ p (n+1) x)
    (h₂ : ∀ x ∈ K, ∀ n : ℕ, -B + ((n:ℝ)+1) * u n x ≤ p (n+n+1) x)
    (he : ∀ x ∈ K, x ∉ S → ∃ n, 0 < u n x)
    {z : X} (hz : z ∈ K) (hzp : ∀ n, p n z ≤ 0)
    (hmin : ∀ x ∈ K, x ∈ S → F z ≤ F x)
    (hint : ∀ x ∈ K, x ∈ S → F x ≤ F z + 1 → x ∈ interior K) :
    ∃ (n : ℕ) (x : X), x ∈ K ∧ IsLocalMin (fun y => F y + r * p (n+1) y) x ∧
      u n x ≤ B + δ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G := fun x : K => F x
  have hg : Continuous G := continuousOn_iff_continuous_domRestrict.mp hf
  let bad : Set K := ((G ⁻¹' Iic (F z+1)) ∩ (Subtype.val ⁻¹' interior K)ᶜ) ∪
    (G ⁻¹' Iic (F z-r*δ))
  have hb : IsCompact bad :=
    (((isClosed_Iic.preimage hg).inter
      (isOpen_interior.preimage continuous_subtype_val).isClosed_compl).union
        (isClosed_Iic.preimage hg)).isCompact
  have hh (x : K) (hx : x ∈ bad) : (x:X) ∉ S := by
    intro hs
    rcases hx with ⟨hf',hx⟩|hf'
    · exact hx (hint x x.property hs hf')
    have ht : F x ≤ F z - r*δ := hf'
    linarith only [ht,hmin x x.property hs,mul_pos hr hd]
  obtain ⟨L,hL⟩ := hK.bddBelow_image hf
  obtain ⟨i,hi⟩ := uniform_escape hb (fun n x => u n x)
    (fun n => (hu n).comp continuous_subtype_val) (fun x => hmono x)
    (fun x hx => he x x.property (hh x hx)) ((F z - L) / r + B)
  let n := i+i
  obtain ⟨x,hx,hfx⟩ := hK.exists_isMinOn ⟨z,hz⟩
    (hf.add ((continuousOn_const (c := r)).mul (hp (n+1)).continuousOn))
  have hle : F x + r * p (n+1) x ≤ F z := (hfx hz).trans (by
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.le (hzp _)))
  have ha : F x ≤ F z+1 := by
    linarith only [hle,hrB,mul_le_mul_of_nonneg_left (h₀ x hx (n+1)) hr.le]
  have hgood : (⟨x,hx⟩ : K) ∉ bad := by
    intro h
    obtain ⟨h₃,h₄⟩ := hi ⟨x,hx⟩ h
    have hv : (F z-L)/r < (i:ℝ)*u i x - B := by linarith only [h₃]
    have hw : L ≤ F x := hL (mem_image_of_mem F hx)
    unfold n at hle
    linarith only [(div_lt_iff₀ hr).mp hv,hw,hle,
      mul_le_mul_of_nonneg_left (h₂ x hx i) hr.le,mul_pos hr h₄]
  have ho : x ∈ interior K := by
    by_contra h
    exact hgood (Or.inl ⟨ha,h⟩)
  refine ⟨n,x,hx,hfx.isLocalMin (mem_interior_iff_mem_nhds.mp ho),?_⟩
  have ht : F z - r*δ < F x := lt_of_not_ge fun h => hgood (Or.inr h)
  apply le_of_mul_le_mul_left _ hr
  linarith only [ht,hle,mul_le_mul_of_nonneg_left (h₁ x hx n) hr.le]


end AncientKRF.Soliton.Band
end
