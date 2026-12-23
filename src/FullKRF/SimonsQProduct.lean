import FullKRF.SimonsTensors
import FullKRF.SimonsContraction

/-! # Polarized curvature reaction valued in a Lie algebra of skew endomorphisms -/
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

namespace Reaction
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {S : Rigidity.Operator V} {c : ℝ}

/-- Curvature in the sign convention of the paper. -/
def form (R : 𝓡) (x y z w : V) := -⟪R x y z,w⟫

def sqPart (e : OrthonormalBasis ι ℝ V) (R S : 𝓡) (x y z w : V) :=
  ∑ i, ⟪R x y (e i),S z w (e i)⟫

def mixed (e : OrthonormalBasis ι ℝ V) (R S : 𝓡) (x y z w : V) :=
  ∑ i, (⟪R x (e i) z,S y (e i) w⟫ - ⟪R x (e i) w,S y (e i) z⟫)

/-- Bilinear expression with diagonal equal to the curvature reaction. -/
def product (e : OrthonormalBasis ι ℝ V) (R S : 𝓡) : 𝓡 :=
  LinearMap.mk₂ ℝ (fun x y =>
    ∑ i, (-S (e i) (R x y (e i)) -
      (2:ℝ) • (R x (e i) * S y (e i) - S y (e i) * R x (e i))))
    (by
      intro x y z
      simp only [map_add,LinearMap.add_apply,add_mul,mul_add,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul]
      abel)
    (by
      intro c x y
      simp only [map_smul,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul,smul_sub,smul_neg,smul_add])
    (by
      intro x y z
      simp only [map_add,LinearMap.add_apply,add_mul,mul_add,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul]
      abel)
    (by
      intro c x y
      simp only [map_smul,LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [two_smul,smul_sub,smul_neg,smul_add])

def Q (e : OrthonormalBasis ι ℝ V) (R : 𝓡) := product e R R

theorem eval (e : OrthonormalBasis ι ℝ V) (R S : 𝓡) (x y : V) :
    product e R S x y = ∑ i, (-S (e i) (R x y (e i)) -
      (2:ℝ) • (R x (e i) * S y (e i) - S y (e i) * R x (e i))) := rfl

theorem valued (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (e : OrthonormalBasis ι ℝ V) (x y : V) : product e R S x y ∈ H := by
  rw [eval]
  exact H.sum_mem fun i _ => H.sub_mem (H.neg_mem (ht.mem _ _))
    (H.smul_mem _ (hs.closed (hr.mem _ _) (ht.mem _ _)))

theorem form_product (hs : System H) (hr : Curvature H R) (ht : Curvature H S)
    (e : OrthonormalBasis ι ℝ V) (x y z w : V) :
    form (product e R S) x y z w = sqPart e R S x y z w + 2 * mixed e R S x y z w := by
  simp only [form,eval,LinearMap.sum_apply,sum_inner,← Finset.sum_neg_distrib,
    sqPart,mixed,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.neg_apply,mul_apply_eq_comp,
    inner_sub_left,inner_neg_left,real_inner_smul_left]
  rw [ht.swap (e i),real_inner_comm (R x y (e i)),hs.skew (hr.mem x (e i)),hs.skew (ht.mem y (e i)) (R x (e i) z) w,
    real_inner_comm (S y (e i) z)]
  ring

end Reaction

end AncientKRF.Paper.Simons
end
