import KRFRank.ExceptionalCoefficient

/-! # Signed top coefficient on a two-weight spectrum -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 650000

variable {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {s : ℕ → ℝ}

variable {V : Finset ι} {i j : ι}
open Classical



variable {a : ℝ}

variable {b : ℝ}

theorem TraceOn.two_weights (h : TraceOn d s V) (hp : Paired d V)
    (u v : ℕ) (hn : V.card = 2*(u+v)) (ha : (V.filter fun i => d i = a).card = 2*u)
    (hs : ∀ i ∈ V, d i = a ∨ d i = b) :
    s (u+v) = a^u*b^v := by
  induction u generalizing V s with
  | zero =>
    rw [zero_add] at hn ⊢
    rw [pow_zero,one_mul]
    refine h.single_weight hp v hn (fun i hi => (hs i hi).resolve_left ?_)
    intro he
    have hh : i ∈ V.filter (fun k => d k = a) := mem_filter.mpr ⟨hi,he⟩
    have ht := card_pos.mpr ⟨i,hh⟩
    omega
  | succ u ih =>
    obtain ⟨i,h₁⟩ := card_pos.mp (show 0 < (V.filter fun i => d i = a).card by omega)
    obtain ⟨hi,hi'⟩ := mem_filter.mp h₁
    obtain ⟨j,hj,hji⟩ := hp.other hi
    have h₂ : j ∈ (V.filter fun k => d k = a).erase i :=
      mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_filter.mpr ⟨mem_of_mem_erase hj,hji.trans hi'⟩⟩
    have ht := h.erase hi hj hji
    have he := hp.erase hi hj hji
    have hn' : ((V.erase i).erase j).card = 2*(u+v) := by
      rw [card_erase_of_mem hj,card_erase_of_mem hi]
      omega
    have ha' : (((V.erase i).erase j).filter fun k => d k = a).card = 2*u := by
      rw [filter_erase,filter_erase,card_erase_of_mem h₂,card_erase_of_mem h₁]
      omega
    have hl := ht.vanish he (u+v+1) (by omega)
    rw [remove_succ] at hl
    rw [Nat.succ_add,sub_eq_zero.mp hl,ih ht he hn' ha' (fun k hk =>
      hs k (mem_of_mem_erase (mem_of_mem_erase hk))),hi',pow_succ',mul_assoc]

end AncientKRF.Soliton.Newton
end
