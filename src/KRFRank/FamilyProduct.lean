import KRFRank.FamilyLocal
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # Parameters for a family on a product with a complex vector space -/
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


def parameterLeft (L : W ≃L[ℂ] F × G) : Space W →L[ℝ] Space F :=
  let R := (L.toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℂ W)
  (ContinuousLinearMap.fst ℝ ℂ W).prod ((ContinuousLinearMap.fst ℝ F G).comp R)

def parameterRight (L : W ≃L[ℂ] F × G) : Space W →L[ℝ] G :=
  (ContinuousLinearMap.snd ℝ F G).comp
    ((L.toContinuousLinearMap.restrictScalars ℝ).comp (ContinuousLinearMap.snd ℝ ℂ W))

def familyProduct (e : (M × G) ≃ₘ⟮I₆,I₅⟯ X) (L : W ≃L[ℂ] F × G)
    (Φ : Space F → M) (v : Space W) : X :=
  e (Φ (parameterLeft L v),parameterRight L v)

theorem familyProduct_regular (e : (M × G) ≃ₘ⟮I₆,I₅⟯ X) (L : W ≃L[ℂ] F × G)
    (h : ContMDiff I₃ I₁ ∞ Φ) :
    ContMDiff I₄ I₅ ∞ (familyProduct (E := E) (Z := Z) (G := G) e L Φ) :=
  e.contMDiff.comp ((h.comp (parameterLeft L).contDiff.contMDiff).prodMk
    (parameterRight L).contDiff.contMDiff)

theorem familyProduct_derivative (e : (M × G) ≃ₘ⟮I₆,I₅⟯ X) (L : W ≃L[ℂ] F × G)
    (h : ContMDiff I₃ I₁ ∞ Φ) (x v : Space W) :
    sprayLinear (E := Z) (familyProduct (E := E) (Z := Z) (G := G) e L Φ) x v =
      mfderiv I₆ I₅ e (Φ (x.1,(L x.2).1),(L x.2).2)
        (sprayLinear (E := E) Φ (x.1,(L x.2).1) (v.1,(L v.2).1),(L v.2).2) := by
  let j := fun y : Space W => (Φ (parameterLeft L y),parameterRight L y)
  have hl := ((parameterLeft L).differentiableAt (x := x)).mdifferentiableAt
  have hr := ((parameterRight L).differentiableAt (x := x)).mdifferentiableAt
  have hf := h.mdifferentiable (by decide) (parameterLeft L x)
  have hj : MDifferentiableAt I₄ I₆ j x := (hf.comp x hl).prodMk hr
  change mfderiv I₄ I₅ (e ∘ j) x v = _
  rw [mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide)) hj]
  have hd : mfderiv I₄ I₆ j x v =
      (mfderiv I₃ I₁ Φ (parameterLeft L x) (parameterLeft L v),parameterRight L v) := by
    change mfderiv I₄ I₆ (fun y => ((Φ ∘ parameterLeft L) y,parameterRight L y)) x v = _
    rw [mfderiv_prodMk (hf.comp x hl) hr,mfderiv_comp x hf hl,
      mfderiv_eq_fderiv,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv]
    rfl
  rw [hd]
  rfl

end AncientKRF.Sphere.Dolbeault
end
