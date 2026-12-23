import KRFRank.CompactContact
import KRFRank.TestContact

/-! # Concentration of parabolic contact points at an interior time -/
noncomputable section
namespace AncientKRF.TwoPlanes
open Set
set_option maxHeartbeats 1000000

def peak (N C r t h a : ℝ) := -h + (N^2)⁻¹ * boost (N^2) (C+N*(t-r)^2) a

theorem peak_bounds {N C r t h a b : ℝ} (hN : 0 < N) (ha : a ≤ C) (hh : 0 ≤ h)
    (hm : peak N C r r 0 b ≤ peak N C r t h a) :
    b + N*(t-r)^2 ≤ a ∧ N^2*h ≤ 1 ∧
      (N^2)⁻¹ * slope (N^2) (C+N*(t-r)^2) a ≤ 1 := by
  have hK := pow_pos hN 2
  have hp := inv_pos.mpr hK
  have hs : (N^2)⁻¹ * slope (N^2) (C+N*(t-r)^2) a ≤ 1 := by
    rw [slope,← mul_assoc,inv_mul_cancel₀ hK.ne',one_mul,boost,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hK.le
      (sub_nonpos.mpr (ha.trans (le_add_of_nonneg_right (by positivity))))
  unfold peak at hm
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,neg_zero,zero_add] at hm
  refine ⟨?_,?_,hs⟩
  · have he : boost (N^2) C b ≤ boost (N^2) (C+N*(t-r)^2) a := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [hh,hm]
    unfold boost at he
    linarith only [le_of_mul_le_mul_left (Real.exp_le_exp.mp he) hK]
  have he : h ≤ (N^2)⁻¹ * boost (N^2) (C+N*(t-r)^2) a := by
    have h₀ : 0 < boost (N^2) C b := Real.exp_pos _
    linarith only [hm,mul_pos hp h₀]
  unfold slope at hs
  linarith only [hs,mul_le_mul_of_nonneg_left he hK.le]

theorem parabolic_contact {P ι : Type*} [TopologicalSpace P] {S : Set P}
    (hs : IsCompact S) {T H A : P → ℝ} (hT : Continuous T) (hH : Continuous H) (hA : Continuous A)
    (D L : ι → P → ℝ) (hD : ∀ i, Continuous (D i)) (hL : ∀ i, Continuous (L i))
    {r ρ : ℝ} (hρ : 0 < ρ) (hn : ∀ y ∈ S, 0 ≤ H y)
    {p : P} (hp : p ∈ S) (hr : T p = r) (hz : H p = 0)
    (ht : ∀ C N : ℝ, 1 ≤ N → ∀ y ∈ S, |T y-r| < ρ →
      IsMaxOn (fun q => peak N C r (T q) (H q) (A q)) S y →
      (N^2)⁻¹ * slope (N^2) (C+N*(T y-r)^2) (A y) ≤ 1 →
      ∀ i, N*(D i y)^2 ≤ L i y) :
    ∃ y ∈ S, A p ≤ A y ∧ T y = r ∧ H y = 0 ∧ ∀ i, D i y = 0 := by
  obtain ⟨C,hC⟩ := (hs.image hA).bddAbove
  have hb : A p ≤ C := hC (mem_image_of_mem _ hp)
  let c := C-A p+1
  have hc : 0 < c := by unfold c; linarith only [hb]
  let G (y : P) := -((H y + (T y-r)^2)/c)
  have hG : Continuous G :=
    ((hH.add ((hT.sub continuous_const).pow 2)).div_const c).neg
  have h0 (y) (hy : y ∈ S) : G y ≤ 0 :=
    neg_nonpos.mpr (div_nonneg (add_nonneg (hn y hy) (sq_nonneg _)) hc.le)
  have h₁ : ∀ k : ℝ, 0 < k → ∃ y ∈ S, A p ≤ A y ∧ k*(0-G y) ≤ 1 ∧
      ∀ i, k*(D i y)^2 ≤ L i y := by
    intro k _
    let N := max (max k 1) (c/ρ^2)
    have hk : k ≤ N := (le_max_left k 1).trans (le_max_left _ _)
    have hN : 1 ≤ N := (le_max_right k 1).trans (le_max_left _ _)
    have hN' := zero_lt_one.trans_le hN
    have he : c ≤ N*ρ^2 := (div_le_iff₀ (pow_pos hρ 2)).mp (le_max_right _ _)
    let Q (q : P) := peak N C r (T q) (H q) (A q)
    have hQ : Continuous Q :=
      hH.neg.add (continuous_const.mul ((continuous_const.mul (hA.sub
        (continuous_const.add (continuous_const.mul ((hT.sub continuous_const).pow 2))))).rexp))
    obtain ⟨y,hy,hm⟩ := hs.exists_isMaxOn ⟨p,hp⟩ hQ.continuousOn
    have hu : A y ≤ C := hC (mem_image_of_mem _ hy)
    have hv : Q p ≤ Q y := hm hp
    unfold Q at hv
    rw [hr,hz] at hv
    obtain ⟨h₁,h₂,h₃⟩ := peak_bounds hN' hu (hn y hy) hv
    have hρ' : |T y-r| < ρ := by
      have hl : N*(T y-r)^2 < N*ρ^2 := by unfold c at he; linarith only [h₁,he,hu]
      have hl' := lt_of_mul_lt_mul_left hl hN'.le
      nlinarith only [hl',hρ,sq_abs (T y-r),abs_nonneg (T y-r)]
    refine ⟨y,hy,le_trans (le_add_of_nonneg_right (by positivity)) h₁,?_,fun i =>
      (mul_le_mul_of_nonneg_right hk (sq_nonneg _)).trans (ht C N hN y hy hρ' hm h₃ i)⟩
    have hi : k ≤ N^2 := hk.trans (by nlinarith)
    unfold G
    rw [zero_sub,neg_neg,← mul_div_assoc,div_le_iff₀ hc,one_mul]
    unfold c
    linarith only [h₁,h₂,hu,mul_le_mul_of_nonneg_right hi (hn y hy),
      mul_le_mul_of_nonneg_right hk (sq_nonneg (T y-r))]
  obtain ⟨y,hy,hA',hG',hD'⟩ := compact_contact hs hG hA D L hD hL h0 h₁
  have hw := (div_eq_zero_iff.mp (neg_eq_zero.mp hG')).resolve_right hc.ne'
  have h2 := add_eq_zero_iff_of_nonneg (hn y hy) (sq_nonneg (T y-r)) |>.mp hw
  exact ⟨y,hy,hA',sub_eq_zero.mp (sq_eq_zero_iff.mp h2.2),h2.1,hD'⟩


end AncientKRF.TwoPlanes
end
