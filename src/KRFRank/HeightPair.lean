import KRFRank.HeightEscape

/-! # Simultaneous trapping and cost bounds for the two orbits -/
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


def near (ρ : ℝ) := interior W.region ∩ {x | -ρ < D.height x}

theorem near_open (ρ : ℝ) : IsOpen (W.near ρ) :=
  isOpen_interior.inter (isOpen_lt continuous_const D.value_cont)

def width := min W.radius V.radius

def budget (ρ : ℝ) := (W.rate + 1)*ρ + (V.rate + 1)*ρ

theorem width_pos : 0 < W.width V := lt_min W.positive V.positive

theorem budget_pos (h : 0 < ρ) : 0 < W.budget V ρ :=
  add_pos (mul_pos (add_pos W.rate_pos one_pos) h) (mul_pos (add_pos V.rate_pos one_pos) h)

theorem narrow : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ W.width V ∧ W.budget V ρ ≤ W.width V / 2 := by
  let L := W.rate + 1 + (V.rate + 1)
  have hl : 0 < L := add_pos (add_pos W.rate_pos one_pos) (add_pos V.rate_pos one_pos)
  have hd := W.width_pos V
  refine ⟨min (W.width V) (W.width V / 2 / L),lt_min hd (by positivity),min_le_left _ _,?_⟩
  rw [budget,← add_mul,mul_comm]
  exact (le_div_iff₀ hl).mp (min_le_right _ _)

def trapped (n : ℕ) (x : X) :=
  ∀ j ≤ n, D.atTime j x ∈ W.region ∧ |D.level j x| ≤ W.radius

theorem trap_of_level {x : X} (hx : x ∈ W.near ρ) (hr : ρ ≤ W.radius)
    (hn : D.level n x ≤ W.radius) : W.trapped n x := by
  have hh : -W.radius ≤ D.height x := (neg_le_neg hr).trans hx.2.le
  intro j hj
  have hu := (D.level_mono x hj).trans hn
  exact ⟨W.propagate (interior_subset hx.1) hh hu,abs_le.mpr ⟨hh.trans (D.ge _ _),hu⟩⟩

def shift (D E : Orbit X) (m : ℕ) (z : X × X) := (D.atTime m z.1,E.atTime m z.2)
def high (D E : Orbit X) (n : ℕ) (z : X × X) := max (D.level n z.1) (E.level n z.2)
def total (D E : Orbit X) (n : ℕ) (z : X × X) := D.price n z.1 + E.price n z.2

theorem shift_cont (D E : Orbit X) (m : ℕ) : Continuous (shift D E m) :=
  ((D.map_cont m).comp continuous_fst).prodMk ((E.map_cont m).comp continuous_snd)

theorem high_cont (D E : Orbit X) (n : ℕ) : Continuous (high D E n) :=
  ((D.level_cont n).comp continuous_fst).max ((E.level_cont n).comp continuous_snd)

theorem total_cont (D E : Orbit X) (n : ℕ) : Continuous (total D E n) :=
  ((D.cost_cont n).comp continuous_fst).add ((E.cost_cont n).comp continuous_snd)

theorem high_mono (D E : Orbit X) (z : X × X) : Monotone (fun n => high D E n z) :=
  fun _ _ h => max_le_max (D.level_mono _ h) (E.level_mono _ h)


end Window
end AncientKRF.Soliton.Band
end
