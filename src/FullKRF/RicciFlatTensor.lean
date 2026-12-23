import FullKRF.CurvatureStabilizer

/-! # A Ricci flat invariant algebraic curvature tensor vanishes -/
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


variable [DecidableEq ι] [FiniteDimensional ℝ V]

theorem Algebraic.zero_of_ricci (h : Algebraic B R) (hd : Invariant R)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hr : ∀ x y, trace ℝ V (ricEnd R x y) = 0) : R = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change R x y = 0
  let H := CurvatureTrace.span R
  let Z : H := ⟨R x y,span_mem R x y⟩
  have h₀ := action_bound B R e he hp h.skew h.alt hd h.bianchi x y
  rw [hr,hr,sub_zero,← trace_sq B e he (h.skew x y)] at h₀
  by_contra hne
  have hZ : Z ≠ 0 := fun hz => hne (congrArg Subtype.val hz)
  exact (not_lt_of_ge h₀) (pairing_pos B H e he hp (skew_span B R h.skew) Z hZ)

end Rigidity

end Paper
end AncientKRF
end
