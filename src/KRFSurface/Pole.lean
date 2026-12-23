import KRFSurface.Orientation
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # A second smooth chart, with transition z ↦ 4/z -/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff ComplexConjugate
namespace AncientKRF.Surface

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
  {e : OnePoint ℂ → M}

/-- The scale 4 is forced by the radius-two normalization of the stereographic chart. -/
def PoleChart (e : OnePoint ℂ → M) : Prop :=
  ∃ w : ℂ → M, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ w ∧
    (∀ z v : ℂ, v ≠ 0 → mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) w z v ≠ 0) ∧
    w 0 = e OnePoint.infty ∧ ∀ z : ℂ, z ≠ 0 → w z = e ((4/z : ℂ) : OnePoint ℂ)

theorem PoleChart.post (he : PoleChart (E := E) e) {f : M → N}
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    PoleChart (E := F) (f ∘ e) := by
  obtain ⟨w,hw,hd,h0,ht⟩ := he
  refine ⟨f ∘ w,hf.comp hw,?_,congrArg f h0,fun z hz => congrArg f (ht z hz)⟩
  intro z v hv
  rw [mfderiv_comp_apply z (hf.mdifferentiableAt (by decide)) (hw.mdifferentiableAt (by decide))]
  exact fun h => hd z v hv (hi _ (h.trans (map_zero _).symm))

theorem pre_linear {w : ℂ → M} (hw : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ w)
    (hd : ∀ z v : ℂ, v ≠ 0 → mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) w z v ≠ 0)
    (C : ℂ →L[ℝ] ℂ) (hc : ∀ v, v ≠ 0 → C v ≠ 0) :
    ∀ z v : ℂ, v ≠ 0 → mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) (w ∘ C) z v ≠ 0 := by
  intro z v hv
  rw [mfderiv_comp_apply z (hw.mdifferentiableAt (by decide))
    (C.contDiff.contMDiff.mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0)),mfderiv_eq_fderiv,C.fderiv]
  exact hd (C z) (C v) (hc v hv)

theorem PoleChart.conjugate (he : PoleChart (E := E) e) :
    PoleChart (E := E) (e ∘ Complex.conjCLE.toHomeomorph.onePointCongr) := by
  obtain ⟨w,hw,hd,h0,ht⟩ := he
  let C := Complex.conjCLE.toContinuousLinearMap
  have hc (v : ℂ) (hv : v ≠ 0) : C v ≠ 0 := fun h => hv
    (Complex.conjCLE.injective (h.trans (map_zero Complex.conjCLE).symm))
  refine ⟨w ∘ C,hw.comp C.contDiff.contMDiff,pre_linear hw hd C hc,?_,?_⟩
  · exact (congrArg w (map_zero C)).trans h0
  · intro z hz
    change w (C z) = e ((conj (4/z) : ℂ) : OnePoint ℂ)
    rw [ht _ (hc z hz),map_div₀,map_ofNat]
    rfl

end AncientKRF.Surface
end
