import KRFRank.HeightOrbit

/-! # A closed set of constrained initial points -/
noncomputable section
open Set Filter Function
open scoped Topology

namespace AncientKRF.Soliton.Band
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type*} [TopologicalSpace X]


structure Window (D : Orbit X) where
  region : Set X
  closed : IsClosed region
  radius : ℝ
  positive : 0 < radius
  rate : ℝ
  one_le : 1 ≤ rate
  control : ∀ x ∈ region, |D.height x| ≤ rate * (D.level 1 x - D.height x)
  forward : ∀ x ∈ region, -radius ≤ D.height x → D.level 1 x ≤ radius →
    D.atTime 1 x ∈ region ∧ x ∈ interior region
  backward : ∀ x, D.atTime 1 x ∈ region → -radius ≤ D.height x →
    D.level 1 x ≤ 0 → x ∈ region
  origin : ∃ p ∈ region, D.height p = 0 ∧ ∀ n, D.atTime n p = p

variable {D : Orbit X}

namespace Window
variable (W : Window D)

def safe : Set X :=
  {x | ∀ n, D.level n x ≤ 0 ∧ (-W.radius < D.level n x → D.atTime n x ∈ W.region)}

theorem safe_closed : IsClosed W.safe := by
  have he : W.safe = ⋂ n : ℕ, {x | D.level n x ≤ 0} ∩
      ({x | D.level n x ≤ -W.radius} ∪ D.atTime n ⁻¹' W.region) := by
    ext x
    simp only [safe,mem_ofPred_eq,mem_iInter,mem_inter_iff,mem_union,mem_preimage,
      imp_iff_not_or,not_lt]
  rw [he]
  exact isClosed_iInter fun n =>
    (isClosed_le (D.level_cont n) continuous_const).inter
      ((isClosed_le (D.level_cont n) continuous_const).union
        (W.closed.preimage (D.map_cont n)))

theorem base : ∃ p ∈ W.safe, ∀ n, D.price n p = 0 := by
  obtain ⟨p,hp,hz,he⟩ := W.origin
  have hl (n : ℕ) : D.level n p = 0 := by rw [Orbit.level,he,hz]
  refine ⟨p,fun n => ⟨(hl n).le,fun _ => by rwa [he]⟩,fun n => ?_⟩
  exact le_antisymm (by simpa only [he,hz,mul_zero] using D.upper n p)
    (by simpa only [hz,mul_zero] using D.lower n p)

theorem safe_height {x : X} (hx : x ∈ W.safe) : D.height x ≤ 0 := by
  simpa only [Orbit.level_start] using (hx 0).1

theorem safe_price {x : X} (hx : x ∈ W.safe) (n : ℕ) : D.price n x ≤ 0 :=
  (D.upper n x).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hx n).1)

theorem safe_interior {x : X} (hx : x ∈ W.safe) (n : ℕ)
    (hn : -W.radius < D.level n x) : D.atTime n x ∈ interior W.region := by
  refine (W.forward _ ((hx n).2 hn) hn.le ?_).2
  rw [← D.level_shift]
  exact (hx _).1.trans W.positive.le

end Window


end AncientKRF.Soliton.Band
end
