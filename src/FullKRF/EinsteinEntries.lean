import FullKRF.EinsteinPair

/-! # Expansion of an endomorphism-valued tensor in an orthonormal basis -/
noncomputable section
namespace AncientKRF
namespace Paper
open CurvatureTrace Rigidity
set_option maxHeartbeats 630000
variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]
namespace Einstein


variable {B : LinearMap.BilinForm ℝ V} [DecidableEq ι]

theorem expansion (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (R : Operator V) (x y z w : V) :
    B (R x y z) w = ∑ l, ∑ k, ∑ j, ∑ i,
      B (e l) w * (B (e k) z * (B (e j) y * (B (e i) x * B (R (e i) (e j) (e k)) (e l)))) := by
  conv_lhs => rw [← expand e he x,← expand e he y,← expand e he z,← expand e he w]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]

end Einstein

end Paper
end AncientKRF
end
