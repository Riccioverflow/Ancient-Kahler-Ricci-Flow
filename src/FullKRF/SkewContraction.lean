import FullKRF.HomForm

/-! # Skew adjoints in the input slot of a space of linear maps -/
noncomputable section
namespace AncientKRF
namespace Paper
open LinearMap CurvatureTrace
namespace Rigidity

set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    {B : LinearMap.BilinForm ℝ V} {A D : Module.End ℝ V}
    {R T : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V}


variable {W : Type*} [AddCommGroup W] [Module ℝ W] [DecidableEq ι]
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)

include he in
theorem skew_repr (hb : B.IsSymm) (ha : Skew B A) (i j : ι) :
    e.repr (A (e i)) j = -e.repr (A (e j)) i := by
  have hp (u : V) (l : ι) : B (e l) u = e.repr u l := by
    rw [proj B e (fun i j h => by rw [he,ite_eq_right h]),he,ite_eq_left rfl,mul_one]
  rw [← hp,← hp]
  exact (show B (e j) (A (e i)) = B (A (e i)) (e j) from hb.eq _ _).trans (ha _ _)

include he in
theorem skew_input (hb : B.IsSymm) (ha : Skew B A)
    (C : LinearMap.BilinForm ℝ W) (L M : V →ₗ[ℝ] W) :
    homForm e C (L.comp A) M = -homForm e C L (M.comp A) := by
  have ha' (i : ι) : A (e i) = ∑ j, e.repr (A (e i)) j • e j :=
    (e.sum_repr _).symm
  rw [homForm_apply,homForm_apply,← Finset.sum_neg_distrib]
  simp only [LinearMap.comp_apply]
  conv_lhs => arg 2; ext i; rw [ha' i,map_sum,map_sum,LinearMap.sum_apply]
  conv_rhs => arg 2; ext i; rw [ha' i,map_sum,map_sum,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_smul,LinearMap.smul_apply,map_smul,map_smul,skew_repr e he hb ha,neg_smul]

end Rigidity

end Paper
end AncientKRF
end
