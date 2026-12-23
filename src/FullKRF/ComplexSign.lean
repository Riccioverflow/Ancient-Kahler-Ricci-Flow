import FullKRF.CurvatureStable

/-! # On a simple Einstein factor the parallel complex structure is unique up to sign -/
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


theorem SymmetricData.complex_sign [FiniteDimensional ℝ V] [DecidableEq ι]
    {c : ℝ} (h : SymmetricData B R c) (hc : c ≠ 0)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hs : Simple R)
    (ha : ParallelJ B R A) (hd : ParallelJ B R D) : A = D ∨ A = -D := by
  have hw : Stable R (LinearMap.ker (A + D)) := by
    intro x y v hv
    have hh : (A + D) * R x y = R x y * (A + D) := by
      rw [add_mul,mul_add,ha.parallel,hd.parallel]
    rw [LinearMap.mem_ker]
    change ((A+D) * R x y) v = 0
    rw [hh,mul_apply_eq_comp,LinearMap.mem_ker.mp hv,map_zero]
  rcases hs _ hw with hi | hz
  · exact Or.inl (h.parallelJ_eq hc e he hp ha hd (LinearMap.ker_eq_bot.mp hi))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (LinearMap.ker_eq_top.mp hz))

end Rigidity

end Paper
end AncientKRF
end
