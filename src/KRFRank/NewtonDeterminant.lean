import KRFRank.NewtonTop

/-! # The square of the last coefficient is the real determinant -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 650000

variable {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {s : ℕ → ℝ}

variable {V : Finset ι} {i j : ι}
open Classical



theorem TraceOn.product_sq (h : TraceOn d s V) (hp : Paired d V) (m : ℕ)
    (hm : V.card = 2*m) : (s m)^2 = ∏ i ∈ V, d i := by
  induction m generalizing V s with
  | zero =>
    have hz : V = ∅ := card_eq_zero.mp (by omega)
    rw [hz,h.first,one_pow,prod_empty]
  | succ m ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < V.card by omega)
    obtain ⟨j,hj,hji⟩ := hp.other hi
    have ht := h.erase hi hj hji
    have he := hp.erase hi hj hji
    have hn : ((V.erase i).erase j).card = 2*m := by
      rw [card_erase_of_mem hj,card_erase_of_mem hi]
      omega
    have hl := ht.vanish he (m+1) (by omega)
    rw [remove_succ] at hl
    have hd : d j = d i := hji
    rw [← mul_prod_erase V d hi,← mul_prod_erase (V.erase i) d hj,
      hd,← ih ht he hn,sub_eq_zero.mp hl]
    ring

theorem TraceLaw.product_sq [Fintype ι] (h : TraceLaw d s) (hp : Paired d univ)
    {m : ℕ} (hm : Fintype.card ι = 2*m) : (s m)^2 = ∏ i, d i := by
  have ht : TraceOn d s univ := ⟨h.first,h.step⟩
  exact ht.product_sq hp m (by rwa [card_univ])

end AncientKRF.Soliton.Newton
end
