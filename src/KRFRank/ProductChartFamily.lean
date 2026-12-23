import KRFRank.FamilyProduct

/-! # The central rank conditions pass to a holomorphic product -/
noncomputable section
open Bundle Manifold Filter Set Function
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] InnerProductSpace.complexToReal
variable {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {Φ Ψ : Space F → M} {x : Space F} {a : M}
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
open DifferentialGeometry.Analysis.Calculus.MapConvergence

variable {G W : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {X : Type*} [TopologicalSpace X] [ChartedSpace Z X] {B : TangentJ 𝓘(ℝ,Z) X}
local notation "I₄" => 𝓘(ℝ,Space W)
local notation "I₅" => 𝓘(ℝ,Z)
local notation "I₆" => ModelWithCorners.prod I₁ 𝓘(ℝ,G)

theorem DominatingChart.product (e : (M × G) ≃ₘ⟮I₆,I₅⟯ X) (L : W ≃L[ℂ] F × G)
    (h : DominatingChart J Φ)
    (he : ∀ (x : M × G) (v : TangentSpace I₆ x),
      mfderiv I₆ I₅ e x (J x.1 v.1,Complex.I • (v.2 : G)) =
        B (e x) (mfderiv I₆ I₅ e x v)) :
    DominatingChart B (familyProduct (E := E) (Z := Z) e L Φ) := by
  have hd := familyProduct_derivative e L h.regular
  let T : M × G → (E × G →L[ℝ] Z) := fun x => mfderiv I₆ I₅ e x
  have hd₀ (z : ℂ) (v : Space W) :
      sprayLinear (E := Z) (familyProduct (E := E) (Z := Z) e L Φ) (z,0) v =
      T (Φ (z,0),0) (sprayLinear (E := E) Φ (z,0) (v.1,(L v.2).1),(L v.2).2) := by
    rw [hd]
    change T (Φ (z,(L 0).1),(L 0).2)
      (sprayLinear (E := E) Φ (z,(L 0).1) (v.1,(L v.2).1),(L v.2).2) = _
    rw [map_zero]
    rfl
  refine ⟨familyProduct_regular e L h.regular,?_,?_,?_⟩
  · intro x v
    let R : Z →ₗ[ℝ] Z := B (familyProduct (E := E) (Z := Z) e L Φ x)
    change sprayLinear (E := Z) (familyProduct (E := E) (Z := Z) e L Φ) x (standard v) =
      R (sprayLinear (E := Z) (familyProduct (E := E) (Z := Z) e L Φ) x v)
    rw [hd,hd]
    have hv : L (standard v).2 = Complex.I • L v.2 := map_smul L Complex.I v.2
    rw [hv]
    refine Eq.trans ?_ (he (Φ (x.1,(L x.2).1),(L x.2).2)
      (sprayLinear (E := E) Φ (x.1,(L x.2).1) (v.1,(L v.2).1),(L v.2).2))
    exact congrArg (fun a => mfderiv I₆ I₅ e (Φ (x.1,(L x.2).1),(L x.2).2)
      (a,Complex.I • (L v.2).2)) (h.holomorphic _ (v.1,(L v.2).1))
  · intro z u
    let y : M × G := (Φ (z,0),0)
    obtain ⟨v,hv⟩ := (e.mfderivToContinuousLinearEquiv (by decide) y).surjective u
    obtain ⟨a,ha⟩ := h.vertical z v.1
    obtain ⟨w,hw⟩ := L.surjective (a,v.2)
    refine ⟨w,?_⟩
    rw [vert_apply,hd₀]
    change T (Φ (z,0),0) (sprayLinear (E := E) Φ (z,0) (0,(L w).1),(L w).2) = u
    rw [hw]
    have eq : (sprayLinear (E := E) Φ (z,0) (0,a),v.2) = (v : E × G) :=
      Prod.ext ha rfl
    exact (congrArg (T y) eq).trans hv
  intro z a b hab
  dsimp only at hab
  rw [hd₀,hd₀] at hab
  simp only [map_zero,Prod.fst_zero,Prod.snd_zero] at hab
  have hi : Injective (T (Φ (z,0),0)) :=
    (e.mfderivToContinuousLinearEquiv (by decide) (Φ (z,0),0)).injective
  have hv := hi hab
  exact h.immersed z (congrArg Prod.fst hv)

end AncientKRF.Sphere.Dolbeault
end
