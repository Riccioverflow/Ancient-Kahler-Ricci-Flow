import KRFSphere.Subharmonic
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.Metric.LocalRealization

/-! # Continuous Levi tests and strictly increasing changes of variable -/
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



theorem continuous_test (hk : IsKahler g J)
    (hr : ContMDiff I₁ Iᵣ ∞ r) (hu : ∀ z, ComplexAt (D := ℂ) J u z) :
    Continuous (fun z => levi g J r (u z) (vel u z 1) (vel u z 1)) := by
  let B (x : M) : TangentSpace I₁ x →L[ℝ] TangentSpace I₁ x →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := fun v => (levi g J r x v).toContinuousLinearMap
      map_add' := by intro v w; ext y; simp
      map_smul' := by intro a w; ext y; simp }
  have hB : ContMDiff I₁ ((I₁).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M => TangentSpace I₁ y →L[ℝ] TangentSpace I₁ y →L[ℝ] ℝ)
        x (B x)) := by
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun x : M => TangentSpace I₁ x →L[ℝ] ℝ) (φ := B)
    intro Y
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun _ : M => ℝ) (φ := fun x => B x (Y x))
    intro Z x
    rw [contMDiffAt_section_iff]
    refine (levi_smooth hk hr Y Z).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards with y
    rfl
  rw [continuous_iff_continuousAt]
  intro z
  have hc := (hu z).regular
  have hw : ContMDiffAt I₀ (I₁).tangent 0 (fun w =>
      (⟨u w,mfderiv I₀ I₁ u w (1:ℂ)⟩ : TangentBundle I₁ M)) z := by
    have ht : ContMDiffAt I₀ (I₀).tangent 0
        (fun w : ℂ => (⟨w,(1:ℂ)⟩ : TangentBundle I₀ ℂ)) z :=
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I₀)).contMDiffAt.comp z
        (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
    exact (ContMDiffAt.contMDiffAt_tangentMap
      (X := (⟨z,(1:ℂ)⟩ : TangentBundle I₀ ℂ)) hc (m:=0) (by decide)).comp z ht
  have hq := (hB.of_le (show 0 ≤ (∞ : WithTop ℕ∞) by decide)).contMDiffAt.comp z
    (hc.of_le (by decide))
  exact (contMDiffAt_totalSpace_iff.mp (hq.clm_bundle_apply₂ (E₃ := Bundle.Trivial M ℝ)
    (F₃ := ℝ) (ψ := fun w => B (u w)) hw hw)).2.continuousAt

theorem increasing_test (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M)
    (hr : ContMDiff I₁ Iᵣ ∞ r) {x : M} {v : TangentSpace I₁ x}
    (h : mvfderiv I₁ r x v ≠ 0 ∨ mvfderiv I₁ r x (J x v) ≠ 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ StrictMono f ∧ 0 < levi g J (f ∘ r) x v v := by
  let A := (mvfderiv I₁ r x v)^2 + (mvfderiv I₁ r x (J x v))^2
  have ha : 0 < A := by unfold A; rcases h with h|h <;> positivity
  let B := levi g J r x v v
  obtain ⟨c,hc⟩ := exists_gt (max 0 (-B / A))
  have hp := (lt_of_le_of_lt (le_max_left _ _) hc)
  have hb := (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) hc)
  let f (t : ℝ) := Real.exp (c*t)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hd : deriv f = fun t => Real.exp (c*t) * c := by
    funext t
    simpa using (((hasDerivAt_id' t).const_mul c).exp).deriv
  have h₂ : deriv (deriv f) (r x) = Real.exp (c*r x) * c * c := by
    rw [hd]
    simpa using ((((hasDerivAt_id' (r x)).const_mul c).exp).mul_const c).deriv
  refine ⟨f,hf,fun a b h => Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h hp),?_⟩
  change 0 < levi g J (fun y => f (r y)) x v v
  rw [levi_apply,hessFun_comp g hf hr,hessFun_comp g hf hr,h₂,hd]
  have hpos : 0 < Real.exp (c*r x)*c*(c*A+B) :=
    mul_pos (mul_pos (Real.exp_pos _) hp) (by linarith only [hb])
  unfold A B at hpos
  rw [levi_apply] at hpos
  linarith only [hpos]

end AncientKRF.Sphere.Calculus
end
