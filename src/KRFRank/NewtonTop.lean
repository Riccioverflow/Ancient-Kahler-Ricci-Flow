import KRFRank.NewtonPair
import Mathlib.Tactic.Positivity

/-! # Termination of the Newton sequence in complex dimension m -/
noncomputable section
open Finset
namespace AncientKRF.Soliton.Newton
set_option maxHeartbeats 650000

variable {ι : Type*} [DecidableEq ι] {d : ι → ℝ} {s : ℕ → ℝ}

variable {V : Finset ι} {i j : ι}
open Classical


theorem TraceOn.vanish (h : TraceOn d s V) (hp : Paired d V) (k : ℕ)
    (hk : V.card < 2*k) : s k = 0 := by
  induction k generalizing s V with
  | zero => omega
  | succ k ih =>
    have he (i : ι) (hi : i ∈ V) : remove s (d i) k = 0 := by
      obtain ⟨j,hj,hd⟩ := hp.other hi
      apply ih (h.erase hi hj hd) (hp.erase hi hj hd)
      rw [card_erase_of_mem hj,card_erase_of_mem hi]
      have h₁ := card_pos.mpr ⟨j,hj⟩
      rw [card_erase_of_mem hi] at h₁
      omega
    have ht := h.step k
    have hz : ∑ i ∈ V, d i * remove s (d i) k = 0 :=
      sum_eq_zero (fun i hi => by rw [he i hi,mul_zero])
    exact (mul_eq_zero.mp (ht.symm.trans hz)).resolve_left (by positivity)

theorem TraceLaw.top [Fintype ι] (h : TraceLaw d s) (hp : Paired d univ)
    {m : ℕ} (hm : Fintype.card ι = 2*m) (i : ι) : remove s (d i) m = 0 := by
  have ht : TraceOn d s univ := ⟨h.first,h.step⟩
  have hi := mem_univ i
  obtain ⟨j,hj,hd⟩ := hp.other hi
  apply (ht.erase hi hj hd).vanish (hp.erase hi hj hd)
  rw [card_erase_of_mem hj,card_erase_of_mem hi,card_univ]
  have h₁ := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨i⟩)
  omega

end AncientKRF.Soliton.Newton
end
