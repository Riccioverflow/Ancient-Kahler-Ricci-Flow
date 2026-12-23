import FullKRF.AxisRestrict
import Mathlib.LinearAlgebra.Determinant

/-! # Skew endomorphisms of an odd dimensional metric space have a kernel -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

variable {D : LinearMap.BilinForm ℝ V}

theorem skew_kernel {d : ℕ}
    (e : Module.Basis (Fin d) ℝ V)
    (he : ∀ i j, D (e i) (e j) = if i = j then 1 else 0)
    (hk : ∀ a b, D (P a) b = -D a (P b)) (hs : ∀ a b, D a b = D b a)
    (ho : Odd d) : ∃ a, P a = 0 ∧ a ≠ 0 := by
  let A := LinearMap.toMatrix e e P
  have hh (i j) : A i j = D (e i) (P (e j)) := by
    have hl := congrArg (D (e i)) (e.sum_repr (P (e j)))
    rw [map_sum] at hl
    simpa [A,LinearMap.toMatrix_apply,smul_eq_mul,he] using hl
  have ht : A.transpose = -A := by
    ext i j
    rw [Matrix.transpose_apply,Matrix.neg_apply,hh,hh,hs,hk]
  have hd := Matrix.det_transpose A
  rw [ht,Matrix.det_neg,Fintype.card_fin,ho.neg_one_pow] at hd
  have hv : LinearMap.det P = 0 := by
    rw [← LinearMap.det_toMatrix e]
    change A.det = 0
    linarith
  obtain ⟨x,hx,hn⟩ := (LinearMap.ker P).ne_bot_iff.mp
    (bot_lt_iff_ne_bot.mp (LinearMap.bot_lt_ker_of_det_eq_zero hv))
  exact ⟨x,hx,hn⟩

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
