import FullKRF.SphereDeviation

/-! # Curvature invariance and one isotropic Jacobi operator force the entire space form tensor -/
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


theorem space_form_of_meridian
    (hs : ∀ x y, B x y = B y x) (hsk : ∀ u v, Skew B (R u v))
    (ha : ∀ x y, R x y = -R y x) (hb : ∀ x y z, R x y z + R y z x + R z x y = 0)
    (hd : Invariant R) (v : V) (hv : 0 < B v v) (k : ℝ) (hk : 0 < k)
    (hr : ∀ w, R w v v = k • (B v v • w - B v w • v)) :
    ∀ x y z, R x y z = k • (B y z • x - B x z • y) := by
  let T := deviation B R k
  have h0 (x : V) : T x v v = 0 := by
    dsimp only [T]
    rw [dev_eval,hr,hs x v,sub_self]
  have h1 (x y : V) : T x y v + T x v y = 0 := by
    have h : R y v (T x v v) - T x v (R y v v) =
        T (R y v x) v v + T x (R y v v) v := dev_action B R k hsk hd y v x v v
    rw [h0,h0,map_zero,hr] at h
    simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,h0,smul_zero,
      sub_zero,zero_sub,zero_add] at h
    have hz : k • (B v v • (T x y v + T x v y)) = 0 := by
      rw [smul_add,smul_add,← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hk.ne')).resolve_left hv.ne'
  have h2 (x y : V) : T x v y = 0 := by
    have hc : T x v y + T v y x + T y x v = 0 := dev_cyclic B R k hs hb x v y
    have hxy := eq_neg_of_add_eq_zero_left (h1 x y)
    have hyx := eq_neg_of_add_eq_zero_right (h1 y x)
    have ha₁ : T v y x = -T y v x := dev_anti B R k ha v y x
    have ha₂ : T y x v = -T x y v := dev_anti B R k ha y x v
    rw [ha₁,hyx,neg_neg,ha₂,hxy,neg_neg] at hc
    exact (smul_eq_zero.mp (show (3:ℝ) • T x v y = 0 from
      (show (3:ℝ) • T x v y = T x v y + T x v y + T x v y by module).trans hc)).resolve_left
        (by norm_num)
  intro x y z
  have h : R y v (T x v z) - T x v (R y v z) =
      T (R y v x) v z + T x (R y v v) z := dev_action B R k hsk hd y v x v z
  rw [h2,h2,h2,map_zero,hr] at h
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,h2,smul_zero,sub_zero,
    zero_add] at h
  have hz := (smul_eq_zero.mp ((smul_eq_zero.mp h.symm).resolve_left hk.ne')).resolve_left hv.ne'
  exact sub_eq_zero.mp hz

end CurvatureTrace

end Paper
end AncientKRF
end
