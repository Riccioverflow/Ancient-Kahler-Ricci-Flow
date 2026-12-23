import KRFSphere.MapArea

/-! # Centering a holomorphic product at a marked point -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection


namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
variable {A A' : Space F → M}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {X : Type*} [TopologicalSpace X] [ChartedSpace Z X] [IsManifold 𝓘(ℝ,Z) ∞ X]
  {B : TangentJ 𝓘(ℝ,Z) X} {q : SmoothRiemannianMetric 𝓘(ℝ,Z) X}
local notation "I₅" => 𝓘(ℝ,Z)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] [SigmaCompactSpace Y] {g : SmoothRiemannianMetric 𝓘(ℝ,D) Y}
  {U : TangentJ 𝓘(ℝ,D) Y}
local notation "I₂" => 𝓘(ℝ,D)


variable [FiniteDimensional ℝ F]
local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₆" => ModelWithCorners.prod I₂ 𝓘(ℝ,F)



omit [IsManifold I₁ ∞ M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ D] [SigmaCompactSpace Y] [T2Space Y] [IsManifold I₂ ∞ Y] in
theorem center_product (e : (Y × F) ≃ₘ⟮I₆,I₁⟯ M)
    (he : ∀ (x : Y × F) (v : TangentSpace I₆ x),
      mfderiv I₆ I₁ e x (U x.1 v.1,Complex.I • (v.2 : F)) =
        J (e x) (mfderiv I₆ I₁ e x v)) (p : M) :
    ∃ (b : (Y × F) ≃ₘ⟮I₆,I₁⟯ M) (y : Y), b (y,0) = p ∧
      ∀ (x : Y × F) (v : TangentSpace I₆ x),
        mfderiv I₆ I₁ b x (U x.1 v.1,Complex.I • (v.2 : F)) =
          J (b x) (mfderiv I₆ I₁ b x v) := by
  let z := (e.symm p).2
  let r : F ≃ₘ⟮𝓘(ℝ,F),𝓘(ℝ,F)⟯ F :=
    { toFun := fun y => y + z
      invFun := fun y => y - z
      left_inv := fun _ => add_sub_cancel_right _ _
      right_inv := fun _ => sub_add_cancel _ _
      contMDiff_toFun := (contDiff_id.add (contDiff_const (c := z))).contMDiff
      contMDiff_invFun := (contDiff_id.sub (contDiff_const (c := z))).contMDiff }
  let a := (Diffeomorph.refl I₂ Y ∞).prodCongr r
  refine ⟨a.trans e,(e.symm p).1,?_,?_⟩
  · change e ((e.symm p).1,(0:F)+z) = _
    rw [zero_add]
    exact e.apply_symm_apply p
  intro x v
  have hd (u : TangentSpace I₆ x) : mfderiv I₆ I₆ a x u = u := by
    change mfderiv I₆ I₆ (Prod.map id r) x u = _
    have hf : HasFDerivAt (⇑r) (ContinuousLinearMap.id ℝ F) x.2 :=
      (hasFDerivAt_id (𝕜 := ℝ) x.2).add_const z
    rw [mfderiv_prodMap mdifferentiableAt_id (r.contMDiff.mdifferentiableAt (by decide)),
      mfderiv_id,mfderiv_eq_fderiv,hf.fderiv]
    rfl
  have h (w : TangentSpace I₆ x) := mfderiv_comp_apply x
    (e.contMDiff.mdifferentiableAt (by decide) (x := a x))
    (a.contMDiff.mdifferentiableAt (by decide)) w
  change mfderiv I₆ I₁ (e ∘ a) x _ = J (e (a x)) (mfderiv I₆ I₁ (e ∘ a) x _)
  rw [h,h,hd,hd]
  exact he (a x) v

end AncientKRF.Sphere.Dolbeault
end
