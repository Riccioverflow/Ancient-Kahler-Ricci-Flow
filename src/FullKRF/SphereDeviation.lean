import FullKRF.CurvatureSpan
import Mathlib.Tactic.Module

/-! # Subtracting a space form from an invariant curvature tensor -/
noncomputable section
namespace AncientKRF
namespace Paper
namespace CurvatureTrace
open LinearMap
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V)
    (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V)


def unitCurv : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V where
  toFun x := {
    toFun y := (B y).smulRight x - (B x).smulRight y
    map_add' := by
      intro y z
      ext w
      simp only [LinearMap.sub_apply,LinearMap.smulRight_apply,map_add,
        LinearMap.add_apply,add_smul,smul_add]
      abel
    map_smul' := by
      intro c y
      ext w
      change B (c • y) w • x - B x w • (c • y) = c • (B y w • x - B x w • y)
      rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
      module }
  map_add' := by
    intro x y
    ext z w
    change B z w • (x+y) - B (x+y) w • z =
      (B z w • x - B x w • z) + (B z w • y - B y w • z)
    rw [map_add,LinearMap.add_apply,add_smul,smul_add]
    abel
  map_smul' := by
    intro c x
    ext z w
    change B z w • (c • x) - B (c • x) w • z = c • (B z w • x - B x w • z)
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    module

def deviation (k : ℝ) := R - k • unitCurv B

theorem dev_eval (k : ℝ) (x y z : V) : deviation B R k x y z =
    R x y z - k • (B y z • x - B x z • y) := rfl

theorem dev_anti (k : ℝ) (ha : ∀ x y, R x y = -R y x) (x y z : V) :
    deviation B R k x y z = -deviation B R k y x z := by
  rw [dev_eval,dev_eval,ha x y,LinearMap.neg_apply,smul_sub,smul_sub]
  abel

theorem dev_cyclic (k : ℝ) (hs : ∀ x y, B x y = B y x)
    (hb : ∀ x y z, R x y z + R y z x + R z x y = 0) (x y z : V) :
    deviation B R k x y z + deviation B R k y z x + deviation B R k z x y = 0 := by
  rw [dev_eval,dev_eval,dev_eval,hs z y,hs z x,hs y x,
    smul_sub,smul_sub,smul_sub,← hb x y z]
  abel

theorem dev_action (k : ℝ) (hs : ∀ u v, Skew B (R u v)) (hd : Invariant R)
    (u v x y z : V) :
    R u v (deviation B R k x y z) - deviation B R k x y (R u v z) =
      deviation B R k (R u v x) y z + deviation B R k x (R u v y) z := by
  have h : R u v (R x y z) - R x y (R u v z) = R (R u v x) y z + R x (R u v y) z :=
    DFunLike.congr_fun (hd u v x y) z
  rw [dev_eval,dev_eval,dev_eval,dev_eval,hs u v x z,hs u v y z,
    map_sub,map_smul,map_sub,map_smul,map_smul,sub_eq_iff_eq_add.mp h]
  simp only [neg_smul,smul_sub,smul_neg]
  abel

end CurvatureTrace

end Paper
end AncientKRF
end
