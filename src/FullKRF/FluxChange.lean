import FullKRF.RankOne
import FullKRF.FluxCancellation

/-! # The frame change law of the first variation flux -/
noncomputable section
open Equiv
namespace AncientKRF
namespace Paper
namespace FormPower
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
variable {l : ℕ}

open Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (α : W [⋀^ι]→ₗ[ℝ] ℝ)


variable (D : V →ₗ[ℝ] W) (w : W)

def flux (u : ι → V) : V := ∑ i, α (update (D ∘ u) i w) • u i

theorem flux_test (u : ι → V) (φ : V →ₗ[ℝ] ℝ) :
    φ (flux α D w u) =
      (α.compLinearMap (D + φ.smulRight w) - α.compLinearMap D) u := by
  have h := rank_one α (D ∘ u) w (φ ∘ u)
  change _ = α (fun i => (D ∘ u) i + (φ ∘ u) i • w) - α (D ∘ u)
  rw [h,flux,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

/-- The frame formula for flux transforms by the determinant.
It does not require the differential D to have full rank. -/
theorem flux_change (β : V [⋀^ι]→ₗ[ℝ] ℝ)
    (b : Module.Basis ι ℝ V) (hb : β b = 1) (v : ι → V) :
    flux α D w v = β v • flux α D w b := by
  have he : β = b.det := by rw [β.eq_smul_basis_det b,hb,one_smul]
  apply b.ext_elem_iff.mpr
  intro i
  let φ := b.coord i
  let A := α.compLinearMap (D + φ.smulRight w) - α.compLinearMap D
  change φ _ = φ _
  rw [map_smul,flux_test,flux_test,he]
  change A v = b.det v • A b
  calc
    A v = (A b • b.det) v := congrArg (fun f : V [⋀^ι]→ₗ[ℝ] ℝ => f v) (A.eq_smul_basis_det b)
    _ = _ := by rw [smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]

end FormPower

end Paper
end AncientKRF
end
