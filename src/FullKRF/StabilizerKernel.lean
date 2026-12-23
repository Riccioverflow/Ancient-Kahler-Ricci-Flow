import FullKRF.CurvatureStabilizer

/-! # A trace-orthogonal endomorphism commuting with curvature is zero in the nonzero Einstein case -/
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


variable {c : ℝ}

theorem Algebraic.ricci_difference (h : Algebraic B R) (x y : V) :
    R x y = ricEnd R y x - ricEnd R x y := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.sub_apply,ricEnd_apply R h.alt,ricEnd_apply R h.alt]
  have hb := h.bianchi x y v
  rw [show R y v x = -R v y x by rw [h.alt y v]; rfl] at hb
  rw [sub_eq_add_neg,eq_add_neg_iff_add_eq]
  exact (eq_neg_of_add_eq_zero_left (show R x y v + R v x y + -(R v y x) = 0 by
    rw [add_right_comm]; exact hb)).trans (neg_neg _)

theorem SymmetricData.centralizer_kernel (h : SymmetricData B R c) (hc : c ≠ 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hs : Skew B A)
    (hcomm : ∀ x y, A * R x y = R x y * A)
    (ho : ∀ x y, trace ℝ V (A * R x y) = 0) : A = 0 := by
  have hh (x y : V) : A * ricEnd R x y = ricEnd R x (A y) := by
    apply LinearMap.ext
    intro v
    change A (ricEnd R x y v) = _
    rw [ricEnd_apply R h.alt,ricEnd_apply R h.alt]
    exact DFunLike.congr_fun (hcomm v x) y
  apply LinearMap.ext
  intro x
  change A x = 0
  have he := ho x (A x)
  rw [h.toAlgebraic.ricci_difference,mul_sub,hh,hh,map_sub,h.ricci,h.ricci,
    ← mul_sub,show B x (A (A x)) = -B (A x) (A x) by rw [hs x,neg_neg]] at he
  by_contra hn
  have hz := (mul_eq_zero.mp he).resolve_left hc
  linarith [hp _ hn]

end Rigidity

end Paper
end AncientKRF
end
