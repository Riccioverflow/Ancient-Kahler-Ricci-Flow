import FullKRF.AxisReal

/-! # A uniform separation estimate for opposite complex structures -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

theorem separation {ι : Type*} [Fintype ι] (a : ι → ι → ℝ) (k : ι)
    (hs : ∑ i, a k i * a i k = -1) :
    1 ≤ ∑ i, ∑ j, |a i j - -a i j| := by
  by_contra! he
  have hr (i : ι) : ∑ j, |a i j| < 1 := by
    refine lt_of_le_of_lt ?_ he
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, |a i j - -a i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    apply Finset.sum_le_sum
    intro j _
    rw [sub_neg_eq_add,← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg (a i j)]
  have hm : |∑ i, a k i * a i k| < 1 := by
    refine lt_of_le_of_lt (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_) (hr k)
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)).trans (hr i).le)
  simp [hs] at hm

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
