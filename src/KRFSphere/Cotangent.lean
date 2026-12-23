import DifferentialGeometry.Geometry.Connection.ExteriorDerivative
import DifferentialGeometry.Geometry.DifferentialForm.Pullback

/-! # Recovering a smooth covector field from a differential one-form
The trivialization calculation reverses DifferentialGeometry.Geometry.DifferentialForm.Cotangent.
See NOTICE-DifferentialGeometry. -/
noncomputable section
open Bundle Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle
open DifferentialGeometry DifferentialGeometry.DifferentialForm
namespace AncientKRF.Sphere
set_option maxHeartbeats 1200000
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem one_form (α : DifferentialForm I M 1) :
    ∃ (θ : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
      (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun x : M => TotalSpace.mk' (E →L[ℝ] ℝ) x (θ x))),
      ofCotangent θ hθ = α := by
  let θ (x : M) : TangentSpace I x →L[ℝ] ℝ :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).symm (α x)
  have he (x : M) : ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (θ x) = α x :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (0 : Fin 1)).apply_symm_apply _
  refine ⟨θ,?_,?_⟩
  · intro x₀
    let ea := trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 1) (TangentSpace I)
        (Bundle.Trivial M ℝ)) x₀
    let ec := trivializationAt (E →L[ℝ] ℝ)
      (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀
    rw [Bundle.Trivialization.contMDiffAt_section_iff ec
      (mem_baseSet_trivializationAt (E →L[ℝ] ℝ)
        (fun x : M => TangentSpace I x →L[ℝ] ℝ) x₀)]
    have hc : ContMDiffAt I 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ) ∞
        (fun x : M => (ea ⟨x,α x⟩).2) x₀ :=
      (Bundle.Trivialization.contMDiffAt_section_iff ea
        (mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[ℝ] ℝ)
          (Bundle.continuousAlternatingMap ℝ (Fin 1) (TangentSpace I)
            (Bundle.Trivial M ℝ)) x₀)).mp (α.contMDiff x₀)
    let L := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
    have hL : ContDiff ℝ ∞ L.symm := L.symm.toLinearIsometry.toContinuousLinearMap.contDiff
    have hcomp : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) ∞
        (fun x : M => L.symm ((ea ⟨x,α x⟩).2)) x₀ :=
      hL.contMDiff.contMDiffAt.comp x₀ hc
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [ea.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (E [⋀^Fin 1]→L[Real] Real)
          (Bundle.continuousAlternatingMap Real (Fin 1) (TangentSpace I)
            (Bundle.Trivial M Real)) x₀),
      ec.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt (E →L[Real] Real)
          (fun x : M => TangentSpace I x →L[Real] Real) x₀)] with x hxa hxc
    apply L.injective
    rw [L.apply_symm_apply,continuousAlternatingMap_trivializationAt_apply,← he x]
    ext v
    rw [hom_trivializationAt_apply]
    simp [L,ContinuousLinearMap.inCoordinates]
  · ext x v
    exact DFunLike.congr_fun (he x) v

end AncientKRF.Sphere
end
