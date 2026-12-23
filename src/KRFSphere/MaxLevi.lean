import KRFSphere.Orientation
import DifferentialGeometry.Geometry.Operator.Hessian.Linearity

/-! # Levi trace at a maximum on a complex C¹ curve -/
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


theorem strict_levi (hk : IsKahler g J) (hu : ∀ z, ComplexAt (D := ℂ) J u z)
    (hr : ContMDiff I₁ Iᵣ ∞ r)
    (hm : ∀ᶠ z in 𝓝 p, z ≠ p → r (u z) < r (u p)) :
    levi g J r (u p) (vel u p 1) (vel u p 1) ≤ 0 := by
  obtain ⟨α,hα,dα⟩ := levi_primitive_value hk hr
  obtain ⟨w,hw⟩ := (hu p).invariant (1:ℂ)
  have he : vel u p w = J (u p) (vel u p 1) := hw
  have h : exteriorDerivative α (u p) ![vel u p 1,vel u p w] ≤ 0 := by
    refine strict_max_form (p := p) α (u := u) (fun z => (hu z).regular) hr hm
      (v := 1) (w := w) ?_
    filter_upwards [orientation hk hu he] with z hz
    rw [hα,hα]
    exact hz (mfderiv I₁ Iᵣ r (u z)).toLinearMap
  rw [dα,he,levi_apply,hk.square,map_neg,map_neg,LinearMap.neg_apply,neg_neg,add_comm] at h
  exact h

variable [SigmaCompactSpace M]

theorem max_levi (hk : IsKahler g J) (hu : ∀ z, ComplexAt (D := ℂ) J u z)
    (hi : ∀ᶠ z in 𝓝 p, z ≠ p → u z ≠ u p) (hr : ContMDiff I₁ Iᵣ ∞ r)
    (hm : ∀ᶠ z in 𝓝 p, r (u z) ≤ r (u p)) :
    levi g J r (u p) (vel u p 1) (vel u p 1) ≤ 0 := by
  obtain ⟨s,hs,hd,hn⟩ := (isClosed_singleton (x := u p)).isOpen_compl.exists_contMDiff_support_eq
    (n := ⊤) I₁
  have hs₀ : s (u p) = 0 := by rw [← notMem_support,hs]; simp
  let V := vel (E := E) u p 1
  let A := levi g J r (u p) V V
  let B := levi g J s (u p) V V
  have h (c : ℝ) (hc : 0 < c) : A + -c * B ≤ 0 := by
    have hsm : ContMDiff I₁ Iᵣ ∞ (fun x => r x + -c * s x + 0) :=
      (hr.add (contMDiff_const.mul hd)).add contMDiff_const
    have he : ∀ᶠ z in 𝓝 p, z ≠ p → r (u z) + -c * s (u z) + 0 < r (u p) + -c * s (u p) + 0 := by
      filter_upwards [hm,hi] with z hz hin hne
      have hp : 0 < s (u z) := by
        refine lt_of_le_of_ne (hn _) (Ne.symm ?_)
        rw [← mem_support,hs]
        exact hin hne
      rw [hs₀]
      nlinarith
    have hj := strict_levi hk hu hsm he
    rw [levi_apply,hessFun_add_mul_add_const g hr hd,
      hessFun_add_mul_add_const g hr hd] at hj
    unfold A B V
    rw [levi_apply,levi_apply]
    linarith only [hj]
  have hc : ContinuousWithinAt (fun c : ℝ => A + -c * B) (Ioi 0) 0 := by fun_prop
  have hp := le_of_tendsto hc (eventually_mem_nhdsWithin.mono (fun c hc => h c hc))
  simpa using hp

end AncientKRF.Sphere.Calculus
end
