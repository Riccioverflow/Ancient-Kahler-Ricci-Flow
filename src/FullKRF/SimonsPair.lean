import FullKRF.SimonsAction

/-! # The orthonormal frame pairing and skew adjointness in a contracted slot -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}


variable {ι : Type*} [Fintype ι]

theorem skew_sum (h : System H) (ha : A ∈ H) (e : OrthonormalBasis ι ℝ V)
    (X Y : EndV) :
    (∑ i, ⟪X (A (e i)),Y (e i)⟫) + (∑ i, ⟪X (e i),Y (A (e i))⟫) = 0 := by
  have he (i) : A (e i) = ∑ j, ⟪e j,A (e i)⟫ • e j := (e.sum_repr' _).symm
  have he' (Z : EndV) (i) : Z (A (e i)) = ∑ j, ⟪e j,A (e i)⟫ • Z (e j) := by
    conv_lhs => rw [he i]
    simp only [map_sum,map_smul]
  simp only [he' X,he' Y,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show ⟪e j,A (e i)⟫ = -⟪e i,A (e j)⟫ by rw [real_inner_comm,h.skew ha],neg_mul,
    neg_add_cancel]

def pair (e : OrthonormalBasis ι ℝ V) (R T : 𝓡) :=
  ∑ i, ∑ j, ∑ k, ⟪R (e i) (e j) (e k),T (e i) (e j) (e k)⟫

theorem pair_zero (e : OrthonormalBasis ι ℝ V) (R : 𝓡) : pair e R 0 = 0 := by
  simp [pair]

theorem pair_pos (e : OrthonormalBasis ι ℝ V) (hr : pair e R R = 0) : R = 0 := by
  let f (i j k : ι) := ⟪R (e i) (e j) (e k),R (e i) (e j) (e k)⟫
  have h₀ : ∀ i j k, 0 ≤ f i j k := fun _ _ _ => real_inner_self_nonneg
  have h₁ (i : ι) : ∑ j, ∑ k, f i j k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => h₀ i j k)).mp hr i (Finset.mem_univ _)
  have h₂ (i j : ι) : ∑ k, f i j k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun k _ => h₀ i j k)).mp (h₁ i) j (Finset.mem_univ _)
  have h₃ (i j k : ι) : R (e i) (e j) (e k) = 0 :=
    inner_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h₀ i j k)).mp
      (h₂ i j) k (Finset.mem_univ _))
  apply e.toBasis.ext
  intro i
  apply e.toBasis.ext
  intro j
  apply e.toBasis.ext
  intro k
  exact h₃ i j k


end AncientKRF.Paper.Simons
end
