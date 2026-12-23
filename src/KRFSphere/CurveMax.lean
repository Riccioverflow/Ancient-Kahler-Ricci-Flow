import KRFSphere.FormChart

/-! # The weak maximum principle in coordinates of the target manifold -/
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
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

variable {u : ℂ → M} {p : ℂ} {r : M → ℝ}

/-- An exterior derivative at a strict maximum on a C¹ curve. -/
theorem strict_max_form (α : DifferentialForm I₁ M 1)
    (hu : ContMDiff I₀ I₁ 1 u) (hr : ContMDiff I₁ Iᵣ ∞ r)
    (hm : ∀ᶠ z in 𝓝 p, z ≠ p → r (u z) < r (u p))
    {v w : ℂ} (hw : ∀ᶠ z in 𝓝 p,
      0 ≤ (show ℝ from mfderiv I₁ Iᵣ r (u z) (mfderiv I₀ I₁ u z v)) *
        (show ℝ from α (u z) (fun _ => mfderiv I₀ I₁ u z w)) -
        (show ℝ from mfderiv I₁ Iᵣ r (u z) (mfderiv I₀ I₁ u z w)) *
        (show ℝ from α (u z) (fun _ => mfderiv I₀ I₁ u z v))) :
    exteriorDerivative α (u p) ![mfderiv I₀ I₁ u p v,mfderiv I₀ I₁ u p w] ≤ 0 := by
  let x := u p
  let f := extChartAt I₁ x ∘ u
  let A := coeff α x ∘ f
  have hf : ContDiffAt ℝ 1 f p :=
    ((contMDiffAt_extChartAt (I := I₁) (x := u p)).comp p (hu p)).contDiffAt
  have ha : ContDiffAt ℝ 1 A p :=
    ((coeff_reg α x).of_le (by decide)).comp p hf
  have ht : ContDiffAt ℝ 1 (r ∘ u) p :=
    ((hr.of_le (by decide)).comp hu).contDiff.contDiffAt
  have df {z : ℂ} (hz : u z ∈ (chartAt E x).source) (a : ℂ) :
      fderiv ℝ f z a = mfderiv I₁ I₁ (extChartAt I₁ x) (u z) (mfderiv I₀ I₁ u z a) := by
    have h := mfderiv_comp_apply z (mdifferentiableAt_extChartAt hz) (hu.mdifferentiableAt (by decide)) a
    rw [mfderiv_eq_fderiv] at h
    exact h
  have dp (a : ℂ) : fderiv ℝ f p a = (mfderiv I₀ I₁ u p a : E) := by
    rw [df (mem_chart_source E x),show u p = x from rfl,mfderiv_extChartAt_self]
    rfl
  have hs : ∀ᶠ z in 𝓝 p, 0 ≤ wedge (r ∘ u) A f v w z := by
    filter_upwards [hw,(hu p).continuousAt.eventually
      ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))] with z hz h'
    have hd (a : ℂ) : fderiv ℝ (r ∘ u) z a =
        mfderiv I₁ Iᵣ r (u z) (mfderiv I₀ I₁ u z a) := by
      have h := mfderiv_comp_apply z (hr.mdifferentiableAt (by decide)) (hu.mdifferentiableAt (by decide)) a
      rw [mfderiv_eq_fderiv] at h
      exact h
    have he (a : ℂ) : A z (fderiv ℝ f z a) = α (u z) (fun _ => mfderiv I₀ I₁ u z a) := by
      rw [df h']
      exact coeff_chart α x h' _
    rw [wedge,he,he,hd,hd]
    exact hz
  have h := strict_max ha hf ht hm hs
  have dA : fderiv ℝ A p = (fderiv ℝ (coeff α x) (f p)).comp (fderiv ℝ f p) :=
    fderiv_comp p ((coeff_reg α x).differentiableAt (by simp)) (hf.differentiableAt one_ne_zero)
  rw [curl,dA,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,dp,dp] at h
  rw [exterior_coeff]
  exact h

end AncientKRF.Sphere.Calculus
end
