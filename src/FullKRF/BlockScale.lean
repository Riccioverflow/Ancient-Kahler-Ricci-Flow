import FullKRF.BlockInjection
import FullKRF.SymmetricScaling

/-! # Limits of homothetic copies of simple nonzero Einstein tensors -/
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


theorem Simple.scale (h : Simple R) {a : ℝ} (ha : a ≠ 0) : Simple (a • R) := by
  intro W hw
  apply h
  intro x y z hz
  have hh : a • R x y z ∈ W := hw x y z hz
  exact (inv_smul_smul₀ ha _ : a⁻¹ • a • R x y z = R x y z) ▸ W.smul_mem a⁻¹ hh

def Block.scaled [Nontrivial V] {c : ℝ} (h : SymmetricData B R c) (hc : c ≠ 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hs : Simple R) (s : ℝ) : Block V where
  B := B
  pos := hp
  R := s • R
  c := s*c
  data := h.scale s
  simple hn := hs.scale (left_ne_zero_of_mul hn)
  flat := by
    rw [smul_eq_zero,mul_eq_zero,or_iff_left (h.nonflat hc hp),or_iff_left hc]

theorem Block.scaled_scalar [Nontrivial V] {c : ℝ} (h : SymmetricData B R c) (hc : c ≠ 0)
    (hp : ∀ v, v ≠ 0 → 0 < B v v) (hs : Simple R) (s : ℝ)
    (hn : c * (Module.finrank ℝ V : ℝ) = 1) : (Block.scaled h hc hp hs s).scalar = s := by
  change s*c*(Module.finrank ℝ V : ℝ) = s
  rw [mul_assoc,hn,mul_one]

end Rigidity

end Paper
end AncientKRF
end
