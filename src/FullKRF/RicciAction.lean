import FullKRF.TraceBound

/-! # Invariance of Ricci contraction under each curvature endomorphism -/
noncomputable section
namespace AncientKRF
namespace Paper
namespace CurvatureTrace

open LinearMap
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) {A : Module.End ℝ V}

variable (R : V →ₗ[ℝ] V →ₗ[ℝ] Module.End ℝ V)


theorem deriv_ricEnd (ha : ∀ x y, R x y = -R y x) (hd : Invariant R) (a b x y : V) :
    ricEnd R (R a b x) y + ricEnd R x (R a b y) =
      R a b * ricEnd R x y - ricEnd R x y * R a b := by
  apply LinearMap.ext
  intro z
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, ricEnd_apply R ha]
  have h := DFunLike.congr_fun (hd a b z x) y
  change R a b (R z x y) - R z x (R a b y) = R (R a b z) x y + R z (R a b x) y at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

theorem invariant_trace [FiniteDimensional ℝ V] (ha : ∀ x y, R x y = -R y x)
    (hd : Invariant R) (a b x y : V) :
    trace ℝ V (ricEnd R (R a b x) y) + trace ℝ V (ricEnd R x (R a b y)) = 0 := by
  rw [← map_add,deriv_ricEnd R ha hd,map_sub,trace_mul_comm,sub_self]

end CurvatureTrace

end Paper
end AncientKRF
end
