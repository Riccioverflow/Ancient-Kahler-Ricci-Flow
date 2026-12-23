import KRFRank.HeightFirst
import KRFRank.FreeMinimum

/-! # Selection of a free minimum with two trapped finite orbits -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]

variable {D E : Orbit X} {ρ : ℝ} {z : X × X} {n m : ℕ}

namespace Window
variable (W : Window D) (V : Window E)


variable [CompactSpace X] [T2Space X]

/-- The bound C is chosen after m and before the second minimization. -/
theorem select {H : X × X → ℝ} {ε : ℝ} {O : Set (X × X)} (ho : IsOpen O)
    (hs : W.safe ×ˢ V.safe ⊆ O) (hH : ContinuousOn H O) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ C : ℝ, 0 < C → ∃ r : ℝ, 0 < r ∧ r*C ≤ ε ∧
      ∃ (n : ℕ) (x : X × X), x ∈ O ∧
        W.trapped n (D.atTime m x.1) ∧ V.trapped n (E.atTime m x.2) ∧
        IsLocalMin (fun y => firstCost D E H ε m y + r * total D E (n+1) (shift D E m y)) x := by
  obtain ⟨ρ,hρ,hr,hB⟩ := W.narrow V
  obtain ⟨m,z,K,hK,hKo,hKy,hz,hsz,hmin,hint⟩ :=
    W.first_minimum V ho hs hH hε hρ hr
  refine ⟨m,fun C hC => ?_⟩
  let B := W.budget V ρ
  have hp : 0 < B := W.budget_pos V hρ
  let r := min (ε/C) (1/B)
  have hr' : 0 < r := lt_min (div_pos hε hC) (div_pos one_pos hp)
  have hrB : r*B ≤ 1 := (le_div_iff₀ hp).mp (min_le_right _ _)
  refine ⟨r,hr',(le_div_iff₀ hC).mp (min_le_left _ _),?_⟩
  let u := fun n y => high D E n (shift D E m y)
  let p := fun n y => total D E n (shift D E m y)
  have h₁ (y) (hy : y ∈ K) (n : ℕ) : -B + u n y ≤ p (n+1) y := by
    simpa only [Nat.cast_one,one_mul,B,p,u] using W.total_tail V hρ hr (hKy y hy) n 1
  have h₂ (y) (hy : y ∈ K) (n : ℕ) : -B + ((n:ℝ)+1) * u n y ≤ p (n+n+1) y := by
    simpa only [Nat.cast_add,Nat.cast_one,B,p,u,add_assoc] using
      W.total_tail V hρ hr (hKy y hy) n (n+1)
  obtain ⟨n,x,hx,hl,hx'⟩ := free_minimum (S := W.safe ×ˢ V.safe)
    hK ((first_cont hH D E ε m).mono hKo) u p
    (fun n => (high_cont D E n).comp (shift_cont D E m))
    (fun n => (total_cont D E n).comp (shift_cont D E m))
    (fun y => high_mono D E (shift D E m y)) hr' hrB (half_pos (W.width_pos V))
    (fun y hy => W.total_bound V hρ hr (hKy y hy)) h₁ h₂
    (fun y hy => W.escape_pair V hr (hKy y hy)) hz (W.total_future V hsz m)
    (fun _ _ h => hmin h) (fun y _ => hint y)
  have hw : u n x ≤ W.width V := by
    unfold B at hx'
    linarith only [hB,hx']
  have ht := W.trapped_pair V hr (hKy x hx) hw
  exact ⟨n,x,hKo hx,ht.1,ht.2,hl⟩


end Window
end AncientKRF.Soliton.Band
end
