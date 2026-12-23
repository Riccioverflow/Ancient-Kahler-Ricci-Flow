import KRFSphere.StrictMax
import KRFSphere.Cotangent
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-! # First derivatives of a one-form in the local coordinates of a curve
The local representation uses DifferentialGeometry.Geometry.DifferentialForm.Basic
and the coordinate identity in Geometry.Connection.ExteriorDerivative.
See NOTICE-DifferentialGeometry. -/
noncomputable section
open Bundle Manifold Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle
open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative exteriorDerivative_apply
  exteriorDerivative_localRepresentation localRep_contDiffOn)
namespace AncientKRF.Sphere.Calculus
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

variable (α : DifferentialForm 𝓘(ℝ,E) M 1) (x : M)

def rep (z : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  (trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 1) (TangentSpace 𝓘(ℝ,E))
      (Bundle.Trivial M ℝ)) x
    ⟨(extChartAt 𝓘(ℝ,E) x).symm z,α ((extChartAt 𝓘(ℝ,E) x).symm z)⟩).2

def coeff (z : E) : E →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (rep α x z)

theorem rep_reg : ContDiffAt ℝ ∞ (rep α x) (extChartAt 𝓘(ℝ,E) x x) :=
  (localRep_contDiffOn α x).contDiffAt (mem_interior_iff_mem_nhds.mp
    ((ModelWithCorners.isInteriorPoint_iff (I := 𝓘(ℝ,E))).mp
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ,E)) (M := M) (x := x))))

theorem coeff_reg : ContDiffAt ℝ ∞ (coeff α x) (extChartAt 𝓘(ℝ,E) x x) := by
  let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact L.symm.toLinearIsometry.toContinuousLinearMap.contDiff.contDiffAt.comp _
    (rep_reg α x)

theorem coeff_eval (z w : E) :
    coeff α x z w = rep α x z (fun _ => w) := rfl

theorem coeff_chart {y : M} (hy : y ∈ (chartAt E x).source)
    (v : TangentSpace 𝓘(ℝ,E) y) :
    coeff α x (extChartAt 𝓘(ℝ,E) x y) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (extChartAt 𝓘(ℝ,E) x) y v) =
      α y (fun _ => v) := by
  have hy' : y ∈ (extChartAt 𝓘(ℝ,E) x).source := by simpa [extChartAt_source] using hy
  let e := trivializationAt E (TangentSpace 𝓘(ℝ,E)) x
  have hm : y ∈ e.baseSet := by rw [TangentBundle.trivializationAt_baseSet]; exact hy
  rw [coeff_eval,rep,(extChartAt 𝓘(ℝ,E) x).left_inv hy',
    continuousAlternatingMap_trivializationAt_apply,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  change α y (fun _ => e.symmL ℝ y (e.continuousLinearMapAt ℝ y v)) = _
  rw [Trivialization.symmL_continuousLinearMapAt e hm v]

theorem rep_deriv (v w : E) :
    extDeriv (rep α x) (extChartAt 𝓘(ℝ,E) x x) ![v,w] =
      fderiv ℝ (coeff α x) (extChartAt 𝓘(ℝ,E) x x) v w -
      fderiv ℝ (coeff α x) (extChartAt 𝓘(ℝ,E) x x) w v := by
  let z := extChartAt 𝓘(ℝ,E) x x
  have h₀ : Fin.removeNth (n := 1) 0 ![v,w] = fun _ : Fin 1 => w := by
    funext i; fin_cases i; rfl
  have h₁ : Fin.removeNth (n := 1) 1 ![v,w] = fun _ : Fin 1 => v := by
    funext i; fin_cases i; rfl
  have hd (a b : E) : fderiv ℝ (fun y => rep α x y (fun _ => b)) z a =
      fderiv ℝ (coeff α x) z a b := by
    let ev := ContinuousLinearMap.apply ℝ ℝ b
    have h := ev.hasFDerivAt.comp z ((coeff_reg α x).differentiableAt (by simp)).hasFDerivAt
    exact DFunLike.congr_fun h.fderiv a
  rw [extDeriv_apply ((rep_reg α x).differentiableAt (by simp)),Fin.sum_univ_two,h₀,h₁]
  norm_num
  simpa [z,sub_eq_add_neg] using congrArg₂ (fun a b : ℝ => a-b) (hd v w) (hd w v)

theorem exterior_coeff (v w : TangentSpace 𝓘(ℝ,E) x) :
    exteriorDerivative α x ![v,w] =
      fderiv ℝ (coeff α x) (extChartAt 𝓘(ℝ,E) x x) v w -
      fderiv ℝ (coeff α x) (extChartAt 𝓘(ℝ,E) x x) w v := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ,E)) x
  let ed := trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 2) (TangentSpace 𝓘(ℝ,E)) (Bundle.Trivial M ℝ)) x
  have hl : (ed ⟨x,exteriorDerivative α x⟩).2 =
      extDeriv (rep α x) (extChartAt 𝓘(ℝ,E) x x) :=
    exteriorDerivative_localRepresentation α (mem_extChartAt_source x)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ,E)) (M := M) (x := x))
  rw [← rep_deriv,← hl,continuousAlternatingMap_trivializationAt_apply]
  change _ = exteriorDerivative α x (e.symmL ℝ x ∘ ![v,w])
  have he (u : TangentSpace 𝓘(ℝ,E) x) : e.symmL ℝ x u = u := by
    have h := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e
      (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ,E)) x) u
    unfold e at h
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (by simp),
      mfderiv_extChartAt_self] at h
    exact h
  apply congrArg (exteriorDerivative α x)
  exact funext fun i => (he (![v,w] i)).symm

end AncientKRF.Sphere.Calculus
end
