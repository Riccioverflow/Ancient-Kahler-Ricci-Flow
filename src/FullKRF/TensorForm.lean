import FullKRF.HomSkew
import FullKRF.LinearizedRigidity

/-! # The explicit invariant inner product and rigidity on the normal space to the orbit -/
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


def innerForm (e : Module.Basis ι ℝ V) (B : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm ℝ (Operator V) := homForm e (homForm e (homForm e B))

theorem innerForm_symm (e : Module.Basis ι ℝ V) (h : B.IsSymm) : (innerForm e B).IsSymm :=
  homForm_symm _ _ (homForm_symm _ _ (homForm_symm _ _ h))

theorem innerForm_pos (e : Module.Basis ι ℝ V) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∀ S, S ≠ 0 → 0 < innerForm e B S S :=
  homForm_pos _ _ (homForm_pos _ _ (homForm_pos _ _ hp))

theorem deriv_lift (A : Module.End ℝ V) (R : Operator V) :
    deriv A R = lift A (lift A (lift A A)) R := by
  ext x y z
  simp only [deriv_apply,lift_apply,LinearMap.sub_apply,LinearMap.add_apply,
    mul_apply_eq_comp,LinearMap.comp_apply]
  abel

variable [DecidableEq ι]

theorem innerForm_skew (e : Module.Basis ι ℝ V)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : B.IsSymm) (A : Module.End ℝ V) (ha : Skew B A) (R T : Operator V) :
    innerForm e B (deriv A R) T = -innerForm e B R (deriv A T) := by
  rw [deriv_lift,deriv_lift]
  exact lift_skew e he hb ha (lift_skew e he hb ha (lift_skew e he hb ha ha)) R T

theorem SymmetricData.normal_zero [FiniteDimensional ℝ V] {c : ℝ}
    (h : SymmetricData B R c) (hc : c ≠ 0)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hb : B.IsSymm) (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (ht : Algebraic B T) (hr : ∀ x y, trace ℝ V (ricEnd T x y) = 0)
    (hl : ∀ x y, deriv (R x y) T + deriv (T x y) R = 0)
    (ho : ∀ X, Skew B X → innerForm e B T (deriv X R) = 0) : T = 0 :=
  h.infinitesimal hc e he hp (innerForm_pos e hp) (innerForm_skew e he hb) ht hr hl ho

end Rigidity

end Paper
end AncientKRF
end
