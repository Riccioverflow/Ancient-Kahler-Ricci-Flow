import KRFHarnack.Trace

/-! # Moving the two contracted spatial indices ahead of the tester indices. -/
namespace AncientKRF.Harnack
variable {ι : Type*} [Fintype ι]

theorem pull_pair (f : ι → ι → ι → ℝ) :
    (∑ a, ∑ i, ∑ j, f a i j) = ∑ i, ∑ j, ∑ a, f a i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem pull_two (f : ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
  simp_rw [pull_pair (f _)]
  exact pull_pair _

theorem pull_three (f : ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ i, ∑ j, f a b c i j) =
      ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, f a b c i j := by
  simp_rw [pull_two (f _)]
  exact pull_pair _

theorem pull_four (f : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ i, ∑ j, f a b c d i j) =
      ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d i j := by
  simp_rw [pull_three (f _)]
  exact pull_pair _

end AncientKRF.Harnack
