import KRFCover.Descent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The common null plane as one standard complex coordinate -/
noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry

namespace AncientKRF.Product
open Whole
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {k : ℕ}

/-- Order the two real coordinates as imaginary, real to match PlaneSplit.rotate. -/
def unpair (k : ℕ) : CSpace (k+1) ≃L[ℝ] ((CSpace k × ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => ((WithLp.toLp 2 (fun i : Fin k => z i.succ),(z 0).im),(z 0).re)
    invFun := fun v => WithLp.toLp 2 (Fin.cons (⟨v.2,v.1.2⟩ : ℂ) (fun i => v.1.1 i))
    left_inv := by
      intro z
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    right_inv := by
      rintro ⟨⟨z,u⟩,v⟩
      ext <;> simp
    map_add' := by intro z w; ext <;> simp
    map_smul' := by intro c z; ext <;> simp }

theorem unpair_inner (z w : CSpace (k+1)) :
    ⟪z,w⟫ = ⟪(unpair k z).1.1,(unpair k w).1.1⟫ +
      (unpair k z).1.2 * (unpair k w).1.2 + (unpair k z).2 * (unpair k w).2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  change ⟪z 0,w 0⟫ + _ = (∑ i : Fin k, ⟪z i.succ,w i.succ⟫) +
    (z 0).im * (w 0).im + (z 0).re * (w 0).re
  rw [real_inner_eq_re_inner ℂ (z 0) (w 0)]
  simp
  ring

theorem unpair_I (z : CSpace (k+1)) :
    unpair k (Complex.I • z) =
      ((Complex.I • (unpair k z).1.1,(unpair k z).2),-(unpair k z).1.2) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · change (Complex.I * z 0).im = (z 0).re
      simp
  · change (Complex.I * z 0).re = -(z 0).im
    simp

end AncientKRF.Product
end
