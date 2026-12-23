import FullKRF.SmithDoubling

/-! # A factor of two in the number of sets for half the diameter -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Topology Filter Metric
namespace Doubling
variable [MetricSpace X] {p q : X} {S : X → X} {R r : ℝ} {γ : ℝ → X}

variable {d : ℝ} {N : ℕ}

theorem refine_cover (h : Orbit γ S p R) (m : Mirror S p R r)
    (hd : d ≤ r) (hc : Cover γ d N) : Cover γ (d/2) (N*2) := by
  classical
  obtain ⟨q,hq⟩ := m.two
  obtain ⟨f,hf⟩ := hc
  let g := fun t : ℝ => f (2*t)
  let y := fun t : ℝ => γ (t - invFun g (g t))
  have near (t : ℝ) : dist (y t) p < R/2 ∨ dist (y t) q < R/2 := by
    apply hq
    dsimp only [y]
    rw [← h.double]
    exact (hf _ _ (show g t = g (invFun g (g t)) from apply_invFun_apply.symm)).trans_le hd
  let bit := fun t : ℝ => decide (dist (y t) p < R/2)
  let e : Fin N × Bool ≃ Fin (N*2) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun t => e (g t, bit t),?_⟩
  intro t u he
  obtain ⟨hg,hb⟩ := Prod.mk.inj (e.injective he)
  have hh : (dist (y t) p < R/2) ↔ (dist (y u) p < R/2) := by
    simpa only [bit, decide_eq_decide] using hb
  have hy : dist (y t) (y u) < R := by
    by_cases ht : dist (y t) p < R/2
    · exact (dist_triangle_right _ _ p).trans_lt (by linarith only [ht,hh.mp ht])
    have hy₁ := (near t).resolve_left ht
    have hy₂ := (near u).resolve_left (mt hh.mpr ht)
    exact (dist_triangle_right _ _ q).trans_lt (by linarith only [hy₁,hy₂])
  dsimp only [y] at hy
  rw [hg,h.diff,sub_sub_sub_cancel_right] at hy
  have h₂ := hf (2*t) (2*u) hg
  rw [h.double,m.expand _ hy] at h₂
  rw [h.diff]
  linarith only [h₂]

theorem covers (h : Orbit γ S p R) (m : Mirror S p R r)
    (hc : Cover γ r N) (k : ℕ) : Cover γ (r/2^k) (N*2^k) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    have hd : r/2^k ≤ r := div_le_self m.pos.le (one_le_pow₀ (by norm_num))
    rw [pow_succ,pow_succ,← div_div,← Nat.mul_assoc]
    exact refine_cover h m hd ih

end Doubling

end AncientKRF.Paper.Smith
end
