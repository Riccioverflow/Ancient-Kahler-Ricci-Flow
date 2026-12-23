import KRFRank.NewtonRemove
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card

/-! # Removing two equal real eigenvalues in the trace recurrence -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 650000

variable {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {s : ℕ → ℝ}

variable {V : Finset ι} {i j : ι}
open Classical


structure TraceOn (d : ι → ℝ) (s : ℕ → ℝ) (V : Finset ι) : Prop where
  first : s 0 = 1
  step : ∀ k : ℕ, ∑ i ∈ V, d i * remove s (d i) k = 2*((k:ℝ)+1)*s (k+1)

def Paired (d : ι → ℝ) (V : Finset ι) : Prop :=
  ∀ a : ℝ, Even (V.filter fun i => d i = a).card

theorem TraceOn.erase (h : TraceOn d s V) (hi : i ∈ V) (hj : j ∈ V.erase i)
    (he : d j = d i) : TraceOn d (remove s (d i)) ((V.erase i).erase j) := by
  have hh : TraceLaw (fun z : V => d z) s :=
    ⟨h.first,fun k => (sum_attach V (fun x => d x * remove s (d x) k)).trans (h.step k)⟩
  refine ⟨h.first,fun k => ?_⟩
  let F := fun x => d x * remove (remove s (d i)) (d x) k
  have ht := remove_trace hh (d i) k
  have hs : ∑ z : V, F z = ∑ z ∈ V, F z := sum_attach V F
  have hf : F j = F i := by unfold F; rw [he]
  change ∑ z : V, F z - 2 * d i * remove (remove s (d i)) (d i) k = _ at ht
  rw [hs,← sum_erase_add _ F hi,← sum_erase_add _ F hj,hf] at ht
  change ∑ z ∈ (V.erase i).erase j, F z = _
  rw [show 2 * d i * remove (remove s (d i)) (d i) k = 2 * F i by unfold F; ring] at ht
  linarith only [ht]

theorem Paired.other (h : Paired d V) (hi : i ∈ V) :
    ∃ j ∈ V.erase i, d j = d i := by
  have h₀ := h (d i)
  have hm : i ∈ V.filter (fun j => d j = d i) := mem_filter.mpr ⟨hi,rfl⟩
  have hp := card_pos.mpr ⟨i,hm⟩
  have he : 0 < ((V.filter (fun j => d j = d i)).erase i).card := by
    rw [card_erase_of_mem hm]
    obtain ⟨k,hk⟩ := h₀
    omega
  obtain ⟨j,hj⟩ := card_pos.mp he
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  obtain ⟨hv,he⟩ := mem_filter.mp hj'
  exact ⟨j,mem_erase.mpr ⟨hne,hv⟩,he⟩

theorem Paired.erase (h : Paired d V) (hi : i ∈ V) (hj : j ∈ V.erase i)
    (he : d j = d i) : Paired d ((V.erase i).erase j) := by
  intro a
  have hh := h a
  rw [filter_erase,filter_erase]
  by_cases ha : d i = a
  · have h₁ : i ∈ V.filter (fun k => d k = a) := mem_filter.mpr ⟨hi,ha⟩
    have h₂ : j ∈ (V.filter (fun k => d k = a)).erase i :=
      mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_filter.mpr ⟨(mem_erase.mp hj).2,he.trans ha⟩⟩
    rw [card_erase_of_mem h₂,card_erase_of_mem h₁, Nat.even_iff]
    rw [Nat.even_iff] at hh
    omega
  have h₁ : i ∉ V.filter (fun k => d k = a) := fun h => ha (mem_filter.mp h).2
  have h₂ : j ∉ V.filter (fun k => d k = a) := fun h => ha (he.symm.trans (mem_filter.mp h).2)
  rw [erase_eq_of_notMem h₁,erase_eq_of_notMem h₂]
  exact hh

end AncientKRF.Soliton.Newton
end
