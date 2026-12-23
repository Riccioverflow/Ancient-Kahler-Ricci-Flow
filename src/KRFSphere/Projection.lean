import KRFSphere.Disk
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Ambient coordinates restricting to local coordinates on a complex disk -/
noncomputable section
open Bundle Manifold Set Function Filter FiberBundle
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {u : ℂ → M} {p : ℂ} {r : M → ℝ}

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open Parallel Dolbeault
variable [FiniteDimensional ℝ E] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open DifferentialGeometry.Geometry.Operator



omit [T2Space M] in
theorem projection (hu : ∀ z, ComplexAt (D := ℂ) J u z) (p : ℂ) :
    ∃ (F : M → ℂ) (S : Set M) (T : Set ℂ), IsOpen S ∧ IsOpen T ∧ p ∈ T ∧
      MapsTo u T S ∧ ContMDiffOn I₁ I₀ ∞ F S ∧ InjOn (F ∘ u) T ∧
      ∀ z ∈ T, Surjective (fderiv ℝ (F ∘ u) z) := by
  let x := u p
  let h := extChartAt I₁ x ∘ u
  have hr : ContDiffAt ℝ 1 h p :=
    ((contMDiffAt_extChartAt (I := I₁) (x := u p)).comp p (hu p).regular).contDiffAt
  have he (w : ℂ) : fderiv ℝ h p w = (vel (E := E) u p w : E) := by
    have e := mfderiv_comp_apply p (mdifferentiableAt_extChartAt (I := I₁)
      (mem_chart_source E x)) ((hu p).regular.mdifferentiableAt (by decide)) w
    rw [mfderiv_eq_fderiv,show u p = x from rfl,mfderiv_extChartAt_self] at e
    exact e
  have hinj : Injective (fderiv ℝ h p).toLinearMap := by
    intro a b hab
    exact (hu p).injective ((he a).symm.trans (hab.trans (he b)))
  obtain ⟨A,hA⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.mpr hinj)
  let L := A.toContinuousLinearMap
  let F := L ∘ extChartAt I₁ x
  have hF : ContDiffAt ℝ 1 (F ∘ u) p := L.contDiff.contDiffAt.comp p hr
  have hd : fderiv ℝ (F ∘ u) p = (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) := by
    change fderiv ℝ (L ∘ h) p = _
    rw [fderiv_comp p L.differentiableAt (hr.differentiableAt (by decide)),L.fderiv]
    exact ContinuousLinearMap.ext fun w => DFunLike.congr_fun hA w
  have hv := hF.hasStrictFDerivAt_fderiv one_ne_zero
  rw [hd] at hv
  let e := hv.toOpenPartialHomeomorph (F ∘ u)
  have hi : (fderiv ℝ (F ∘ u) p).IsInvertible := ⟨_,hd.symm⟩
  have ht : ∀ᶠ z in 𝓝 p, u z ∈ (chartAt E x).source ∧ z ∈ e.source ∧
      (fderiv ℝ (F ∘ u) z).IsInvertible :=
    ((hu p).regular.continuousAt.eventually
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))).and
      ((e.open_source.eventually_mem hv.mem_toOpenPartialHomeomorph_source).and
        ((hF.continuousAt_fderiv one_ne_zero).eventually hi.eventually_nhds))
  obtain ⟨T,hT,ho,hp⟩ := mem_nhds_iff.mp ht
  refine ⟨F,_,T,(chartAt E x).open_source,ho,hp,fun z hz => (hT hz).1,?_,?_,
    fun z hz => (hT hz).2.2.surjective⟩
  · intro y hy
    exact (L.contDiff.contDiffAt.contMDiffAt.comp y
      (contMDiffAt_extChartAt' hy)).contMDiffWithinAt
  · exact e.injOn.mono (fun z hz => (hT hz).2.1)

end AncientKRF.Sphere.Calculus
end
