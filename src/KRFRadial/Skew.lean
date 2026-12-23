/-
Adapted from DifferentialGeometry, Analysis/Calculus/Potential.lean
Copyright 2026 The DifferentialGeometry contributors. Apache-2.0.
Modified for AncientKRF to estimate the error for nonclosed one-forms.
See DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE.
-/
import KRFRadial.Local

noncomputable section
open Bundle Manifold Set Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Analysis.Calculus

namespace AncientKRF
namespace Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I₀" => 𝓘(ℝ,E)

def linear (α : DifferentialForm I₀ E 1) (z : E) : E →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (rep α z)

theorem value (α : DifferentialForm I₀ E 1) (z v : E) :
    linear α z v = α z (fun _ => v) := by
  rw [← rep_eval]
  simp [linear]

theorem regular (α : DifferentialForm I₀ E 1) : ContDiff ℝ ∞ (linear α) := by
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  exact L.contDiff.comp (smooth α)

theorem skew (α : DifferentialForm I₀ E 1) (z v w : E) :
    fderiv ℝ (linear α) z v w - fderiv ℝ (linear α) z w v =
    exteriorDerivative α z ![v,w] := by
  have hrep := (smooth α).differentiable (by simp) z
  have hext := congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L ![v,w]) (model_d α z)
  rw [rep_eval] at hext
  let rep := rep α
  let omega : E → E →L[Real] Real :=
    fun y => (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real) (0 : Fin 1)).symm (rep y)
  have homega : HasFDerivAt omega
      ((ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real)
        (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap.comp
        (fderiv Real rep z)) z :=
    (ofSubsingletonLIE (𝕜 := Real) (E := E) (F := Real)
      (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp z
      hrep.hasFDerivAt
  rw [extDeriv_apply hrep ![v, w]] at hext
  have hremove0 : (Fin.removeNth (n := 1) 0 ![v, w]) = fun _ : Fin 1 => w := by
    funext i
    fin_cases i
    rfl
  have hremove1 : (Fin.removeNth (n := 1) 1 ![v, w]) = fun _ : Fin 1 => v := by
    funext i
    fin_cases i
    rfl
  rw [Fin.sum_univ_two] at hext
  rw [hremove0, hremove1] at hext
  norm_num at hext
  have heval (u q : E) :
      fderiv Real (fun y => rep y (fun _ : Fin 1 => q)) z u =
        fderiv Real omega z u q := by
    have hfun : (fun y => rep y (fun _ : Fin 1 => q)) = fun y => omega y q := by
      funext y
      simp [omega]
    have hvalue := homega.clm_apply (hasFDerivAt_const q z)
    rw [hfun, hvalue.fderiv, homega.fderiv]
    simp
  rw [heval v w, heval w v] at hext
  exact hext

end Radial
end AncientKRF
