import KRFSphere.TestLevi
import KRFSphere.Projection

/-! # Detecting a nonconstant test on a complex tangent plane -/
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
theorem derivative_plane (hk : IsKahler g J) (hu : ComplexAt (D := ℂ) J u p)
    (hr : ContMDiff I₁ Iᵣ ∞ r) (hd : ∃ w : ℂ, fderiv ℝ (r ∘ u) p w ≠ 0) :
    mvfderiv I₁ r (u p) (vel u p 1) ≠ 0 ∨
      mvfderiv I₁ r (u p) (J (u p) (vel u p 1)) ≠ 0 := by
  let D := vel (E := E) u p
  let L := (g.inner (u p) (D 1)).toLinearMap
  have hin : Injective D := hu.injective
  have hl : 0 < L (D 1) :=
    g.pos _ _ (fun h => one_ne_zero (hin (h.trans (map_zero _).symm)))
  obtain ⟨t,ht⟩ := hu.invariant (1:ℂ)
  let y : ℂ := t
  have he : D y = J (u p) (D 1) := ht
  have hi : y.im ≠ 0 := by
    have h : 0 < test D (J (u p)) y L := by
      rw [test_sq (hk.square _) he]
      positivity
    intro h'
    rw [test_im,h',zero_mul] at h
    exact lt_irrefl _ h
  let R := fderiv ℝ (r ∘ u) p
  have hR (a : ℂ) : R a = mvfderiv I₁ r (u p) (D a) := by
    have h := mfderiv_comp_apply p (hr.mdifferentiableAt (by decide))
      (hu.regular.mdifferentiableAt (by decide)) a
    rw [mfderiv_eq_fderiv] at h
    exact h
  by_contra! hn
  have hz : R 1 = 0 := (hR 1).trans hn.1
  have hy : R y = 0 := by rw [hR,he]; exact hn.2
  have decomp (w : ℂ) : R w = w.re * R 1 + w.im * R Complex.I := by
    have h : w = w.re • (1:ℂ) + w.im • Complex.I := by simp [Complex.real_smul]
    conv_lhs => rw [h]
    simp only [map_add,map_smul,smul_eq_mul]
  rw [decomp,hz,mul_zero,zero_add] at hy
  obtain ⟨w,hw⟩ := hd
  apply hw
  change R w = 0
  rw [decomp,hz,(mul_eq_zero.mp hy).resolve_left hi]
  ring

theorem test_germ (hu : ∀ z, ComplexAt (D := ℂ) J u z)
    {F : M → ℂ} {S : Set M} (ho : IsOpen S) (hp : u p ∈ S)
    (hF : ContMDiffOn I₁ I₀ ∞ F S)
    (hs : Surjective (fderiv ℝ (F ∘ u) p))
    {q : ℂ} (hne : (F ∘ u) p ≠ q) :
    ∃ r : M → ℝ, ContMDiff I₁ Iᵣ ∞ r ∧ (∃ w : ℂ, fderiv ℝ (r ∘ u) p w ≠ 0) ∧
      (∀ᶠ z in 𝓝 p, r (u z) = -‖(F ∘ u) z - q‖^2 - ‖(F ∘ u) z - (F ∘ u) p‖^2) := by
  let W := F ∘ u
  let f := fun w : ℂ => -‖w-q‖^2 - ‖w-W p‖^2
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub (contDiff_const (c := q)))).neg.sub
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub (contDiff_const (c := W p))))
  have hG : ContMDiffOn I₁ Iᵣ ∞ (f ∘ F) S := hf.contMDiff.comp_contMDiffOn hF
  obtain ⟨r,hr,he⟩ := exists_smooth_germ ho hp hG
  have hw : r ∘ u =ᶠ[𝓝 p] f ∘ W := he.comp_tendsto (hu p).regular.continuousAt
  refine ⟨r,hr,?_,hw⟩
  have hW : ContDiffAt ℝ 1 W p :=
    (((hF.contMDiffAt (ho.mem_nhds hp)).of_le (by decide)).comp p (hu p).regular).contDiffAt
  have h := (hW.differentiableAt one_ne_zero).hasFDerivAt
  have hd := ((h.sub_const q).norm_sq.neg.sub (h.sub_const (W p)).norm_sq)
  obtain ⟨w,hv⟩ := hs (W p - q)
  refine ⟨w,?_⟩
  rw [hw.fderiv_eq]
  change fderiv ℝ ((-(fun z => ‖W z-q‖^2)) - (fun z => ‖W z-W p‖^2)) p w ≠ 0
  rw [hd.fderiv]
  change fderiv ℝ W p w = W p - q at hv
  have hp' := real_inner_self_pos.mpr (show W p - q ≠ 0 from sub_ne_zero.mpr hne)
  simp only [sub_apply,neg_apply,
    smul_apply,ContinuousLinearMap.comp_apply,hv,sub_self,
    innerSL_apply_apply,inner_zero_left,smul_zero,sub_zero]
  simpa using hp'.ne'

end AncientKRF.Sphere.Calculus
end
