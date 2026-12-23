import FullKRF.CurvatureStabilizer

/-! # Trace orthogonality forces an infinitesimal symmetry to centralize curvature -/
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


variable [DecidableEq ι] {c : ℝ}

theorem SymmetricData.commutes (h : SymmetricData B R c)
    (e : Module.Basis ι ℝ V) (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v)
    (hf : Fixes R A) (ho : ∀ D ∈ CurvatureTrace.span R, trace ℝ V (A * D) = 0)
    (x y : V) : A * R x y = R x y * A := by
  let H := CurvatureTrace.span R
  let Z : H := ⟨_,hf.bracket x y⟩
  have hz : Fixes R Z.val := span_fixes h.invariant Z.property
  have h₀ := ho _ (hz.bracket x y)
  rw [mul_sub,map_sub,← mul_assoc,← mul_assoc,trace_mul_comm ℝ (A * Z.val) (R x y),
    ← mul_assoc] at h₀
  have ht : trace ℝ V (Z.val * Z.val) = 0 := by
    change trace ℝ V ((A * R x y - R x y * A) * Z.val) = 0
    rw [sub_mul,map_sub]
    exact sub_eq_zero.mpr (sub_eq_zero.mp h₀).symm
  have hZ : Z = 0 := by
    by_contra hn
    have hpos := pairing_pos B H e he hp (skew_span B R h.skew) Z hn
    rw [pairing_apply,ht,neg_zero] at hpos
    exact lt_irrefl _ hpos
  exact sub_eq_zero.mp (congrArg Subtype.val hZ)

end Rigidity

end Paper
end AncientKRF
end
