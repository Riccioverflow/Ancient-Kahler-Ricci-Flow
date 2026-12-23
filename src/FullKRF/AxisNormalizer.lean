import FullKRF.AxisRows
import FullKRF.SkewTrace
import Mathlib.Tactic.NoncommRing

/-! # The skew endomorphisms in a subspace which normalize it form a Lie algebra -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}


open CurvatureTrace
variable (D : LinearMap.BilinForm ℝ V) (K : Submodule ℝ (Module.End ℝ V))

def normalPart : Submodule ℝ (Module.End ℝ V) where
  carrier := {A | A ∈ K ∧ Skew D A ∧ ∀ X ∈ K, A*X-X*A ∈ K}
  zero_mem' := by
    refine ⟨K.zero_mem,?_,?_⟩
    · intro z w; simp
    · intro X _; simp
  add_mem' := by
    rintro A B ⟨ha,sa,ma⟩ ⟨hb,sb,mb⟩
    refine ⟨K.add_mem ha hb,?_,?_⟩
    · intro z w
      simp only [LinearMap.add_apply,map_add,sa z w,sb z w,neg_add]
    intro X hx
    rw [add_mul,mul_add,add_sub_add_comm]
    exact K.add_mem (ma X hx) (mb X hx)
  smul_mem' := by
    rintro c A ⟨ha,sa,ma⟩
    refine ⟨K.smul_mem c ha,?_,?_⟩
    · intro z w
      simp only [LinearMap.smul_apply,map_smul,sa z w,smul_neg]
    intro X hx
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact K.smul_mem c (ma X hx)

theorem normalPart_closed (ha : P ∈ normalPart D K) (hb : Q ∈ normalPart D K) :
    P*Q-Q*P ∈ normalPart D K := by
  refine ⟨ha.2.2 Q hb.1,?_,?_⟩
  · intro z w
    have sa := ha.2.1
    have sb := hb.2.1
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub,LinearMap.sub_apply,
      sa (Q z) w,sb (P z) w,sb z,sa z,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub]
    ring
  intro X hx
  rw [show (P*Q-Q*P)*X-X*(P*Q-Q*P) =
    (P*(Q*X-X*Q)-(Q*X-X*Q)*P) - (Q*(P*X-X*P)-(P*X-X*P)*Q) by noncomm_ring]
  exact K.sub_mem (ha.2.2 _ (hb.2.2 X hx)) (hb.2.2 _ (ha.2.2 X hx))

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
