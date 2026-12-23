import KRFRadial.Estimate
import DifferentialGeometry.Geometry.DifferentialForm.Pullback
noncomputable section
open Bundle Manifold Set Filter ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Analysis.Calculus

namespace AncientKRF
namespace Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I₀" => 𝓘(ℝ,E)
variable {k : ℕ}

def rep (α : DifferentialForm I₀ E k) (x : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) (TangentSpace I₀)
      (Bundle.Trivial E ℝ)) (0:E)
      ⟨(extChartAt I₀ (0:E)).symm x, α ((extChartAt I₀ (0:E)).symm x)⟩).2

theorem smooth (α : DifferentialForm I₀ E k) : ContDiff ℝ ∞ (rep α) := by
  have h := localRep_contDiffOn α (0:E)
  have he : (extChartAt I₀ (0:E)).target = univ := by simp
  rw [he,contDiffOn_univ] at h
  exact h

theorem model_d (α : DifferentialForm I₀ E k) (z : E) :
    extDeriv (rep α) z = rep (exteriorDerivative α) z := by
  have he := exteriorDerivative_localRepresentation (α := α) (x₀ := (0:E)) (x := z)
    (by simp) BoundarylessManifold.isInteriorPoint
  exact he.symm

theorem rep_eval (α : DifferentialForm I₀ E k) (z : E) (v : Fin k → E) :
    rep α z v = α z v := by
  change (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) (TangentSpace I₀)
      (Bundle.Trivial E ℝ)) (0:E) ⟨z,α z⟩).2 v = _
  rw [continuousAlternatingMap_trivializationAt_apply]
  apply congrArg (α z)
  funext i
  let e := trivializationAt E (TangentSpace I₀) (0:E)
  have h : z ∈ e.baseSet := by simp [e]
  have m : e.continuousLinearMapAt ℝ z (v i) = v i := by
    have hi := TangentBundle.continuousLinearMapAt_trivializationAt (I := I₀) (x₀ := (0:E)) (x := z) (by simp)
    have hd : (extChartAt I₀ (0:E) : E → E) = id := rfl
    rw [hd,mfderiv_id] at hi
    exact DFunLike.congr_fun hi (v i)
  change e.symmL ℝ z (v i) = v i
  exact (congrArg (e.symmL ℝ z) m.symm).trans (e.symmL_continuousLinearMapAt h (v i))

end Radial
end AncientKRF
