import FullKRF.PeriodComparison

/-! # Scalar curvatures, complex dimensions and periods of the marked compact factors -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {m l : ℕ} {a α e x y u v A V R S t : ℝ}

/-- Numerical information recorded at one center. The period of a
factor is used only above the designated scalar threshold. -/
structure FactorPeriods (m : ℕ) where
  count : ℕ
  card : count ≤ m
  s : Fin count → ℝ
  pos : ∀ i, 0 < s i
  sum : ∑ i, s i = 1
  dim : Fin count → ℕ
  dim_pos : ∀ i, 0 < dim i
  vol : Fin count → ℝ
  vol_pos : ∀ i, 0 < vol i
  period : Fin count → ℝ

namespace FactorPeriods
variable (P Q : FactorPeriods m)

abbrev Above (a : ℝ) := {i : Fin P.count // a ≤ P.s i}

def total (a : ℝ) := ∑ i : P.Above a, P.s i.val

theorem total_ge (ha : 0 ≤ a) : 1 - m*a ≤ P.total a := by
  let J := {i : Fin P.count // ¬a ≤ P.s i}
  have hj : Fintype.card J ≤ m := by
    apply le_trans (Fintype.card_le_of_injective (fun i : J => i.val) Subtype.val_injective)
    rw [Fintype.card_fin]
    exact P.card
  have hb : ∑ i : J, P.s i.val ≤ m*a := by
    calc
      _ ≤ ∑ _i : J, a := Finset.sum_le_sum (fun i _ => (lt_of_not_ge i.property).le)
      _ = Fintype.card J * a := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) ha
  have he : P.total a + ∑ i : J, P.s i.val = 1 :=
    (Fintype.sum_subtype_add_sum_subtype (fun i => a ≤ P.s i) P.s).trans P.sum
  linarith

theorem sum_le {ι : Type*} [Fintype ι] (j : ι → Fin P.count)
    (hj : Function.Injective j) : ∑ i, P.s (j i) ≤ 1 := by
  rw [← P.sum]
  exact Finset.sum_le_sum_of_injOn j hj.injOn (Finset.subset_univ _)
    (fun i _ => le_rfl) (fun i _ _ => (P.pos i).le)

def Estimates (R a e : ℝ) : Prop :=
  ∀ i, a/2 ≤ P.s i → PeriodBand e (R*P.s i) (P.vol i) (P.period i) (P.dim i)

def Same (i : Fin P.count) (j : Fin Q.count) : Prop :=
  P.dim i = Q.dim j ∧ P.vol i = Q.vol j ∧ P.period i = Q.period j

/-- Precisely the part of Lemmas 3.10 and 3.11 needed for transport. -/
def Match (a : ℝ) : Prop :=
  ∃ j : P.Above a → Fin Q.count, Function.Injective j ∧
    ∀ i, P.Same Q i.val (j i) ∧ a/2 ≤ Q.s (j i)

def Tracked (a : ℝ) : Prop :=
  ∃ j : P.Above (4*a) → Fin Q.count, Function.Injective j ∧
    ∀ i, P.Same Q i.val (j i) ∧ 2*a < Q.s (j i)

variable {P Q} {T : FactorPeriods m}

theorem Same.trans {i j k} (h : P.Same Q i j) (h' : Q.Same T j k) : P.Same T i k :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩

theorem tracked_self (P : FactorPeriods m) (ha : 0 < a) : P.Tracked P a := by
  refine ⟨Subtype.val,Subtype.val_injective,fun i => ⟨⟨rfl,rfl,rfl⟩,?_⟩⟩
  linarith only [i.property,ha]

end FactorPeriods

end Paper
end AncientKRF
end
