import KRFRank.HolomorphicMotion

/-! # Composition adds the parameter derivatives at the identity -/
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


local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "I₇" => ModelWithCorners.prod I₁ 𝓘(ℝ,F)
local notation "I₈" => ModelWithCorners.prod I₁ 𝓘(ℝ,W)
variable {A : M × F → M} {D : M × G → M} {c : ℂ → M}

def composeMotion (L : W ≃L[ℂ] F × G) (A : M × F → M) (D : M × G → M)
    (x : M × W) := D (A (x.1,(L x.2).1),(L x.2).2)

theorem Motion.compose_linear (h : Motion J A) (k : Motion J D)
    (L : W ≃L[ℂ] F × G) (x : M × W) (v : E × W) :
    motionLinear (E := E) (composeMotion L A D) x v =
    motionLinear (E := E) D (A (x.1,(L x.2).1),(L x.2).2)
      (motionLinear (E := E) A (x.1,(L x.2).1) (v.1,(L v.2).1),(L v.2).2) := by
  let P := (ContinuousLinearMap.fst ℝ F G).comp (L.toContinuousLinearMap.restrictScalars ℝ)
  let Q := (ContinuousLinearMap.snd ℝ F G).comp (L.toContinuousLinearMap.restrictScalars ℝ)
  have df : MDifferentiableAt I₈ I₁ Prod.fst x := mdifferentiableAt_fst
  have ds : MDifferentiableAt I₈ 𝓘(ℝ,W) Prod.snd x := mdifferentiableAt_snd
  have dp := P.differentiableAt.mdifferentiableAt (x := x.2)
  have dq := Q.differentiableAt.mdifferentiableAt (x := x.2)
  let u := fun y : M × W => (y.1,(P ∘ Prod.snd) y)
  let j := fun y : M × W => ((A ∘ u) y,(Q ∘ Prod.snd) y)
  have du : MDifferentiableAt I₈ I₇ u x := df.prodMk (dp.comp x ds)
  have da := h.regular.mdifferentiable (by decide) (u x)
  have dj : MDifferentiableAt I₈ I₆ j x := (da.comp x du).prodMk (dq.comp x ds)
  change mfderiv I₈ I₁ (D ∘ j) x v = _
  rw [mfderiv_comp_apply x (k.regular.mdifferentiableAt (by decide)) dj]
  have hd : mfderiv I₈ I₆ j x v =
      (motionLinear (E := E) A (x.1,(L x.2).1) (v.1,(L v.2).1),(L v.2).2) := by
    unfold j
    rw [mfderiv_prodMk (da.comp x du) (dq.comp x ds),mfderiv_comp x da du]
    unfold u
    rw [mfderiv_prodMk df (dp.comp x ds),mfderiv_fst,mfderiv_comp x dp ds,
      mfderiv_comp x dq ds,mfderiv_snd,mfderiv_eq_fderiv,mfderiv_eq_fderiv,P.fderiv,Q.fderiv]
    rfl
  rw [hd]
  rfl

theorem Motion.compose (h : Motion J A) (k : Motion J D) (L : W ≃L[ℂ] F × G) :
    Motion J (composeMotion L A D) := by
  let P := (ContinuousLinearMap.fst ℝ F G).comp (L.toContinuousLinearMap.restrictScalars ℝ)
  let Q := (ContinuousLinearMap.snd ℝ F G).comp (L.toContinuousLinearMap.restrictScalars ℝ)
  refine ⟨k.regular.comp ((h.regular.comp (contMDiff_fst.prodMk
    (P.contDiff.contMDiff.comp contMDiff_snd))).prodMk
    (Q.contDiff.contMDiff.comp contMDiff_snd)),?_,?_⟩
  · intro x
    simp [composeMotion,h.initial,k.initial]
  intro x v
  let R : E →ₗ[ℝ] E := J (composeMotion L A D x)
  change _ = R _
  rw [h.compose_linear k,h.compose_linear k]
  simp only [map_smul,Prod.smul_fst,Prod.smul_snd]
  exact (congrArg (fun a => motionLinear (E := E) D (A (x.1,(L x.2).1),(L x.2).2)
    (a,Complex.I • (L v.2).2)) (h.complex _ (v.1,(L v.2).1))).trans (k.complex (A (x.1,(L x.2).1),(L x.2).2)
      (motionLinear (E := E) A (x.1,(L x.2).1) (v.1,(L v.2).1),(L v.2).2))

theorem Motion.compose_velocities (h : Motion J A) (k : Motion J D)
    (L : W ≃L[ℂ] F × G) (x : M) (w : W) :
    velocities (E := E) (composeMotion L A D) x w =
    velocities (E := E) A x (L w).1 + velocities (E := E) D x (L w).2 := by
  change motionLinear (E := E) (composeMotion L A D) (x,0) (0,w) = _
  rw [h.compose_linear k]
  simp only [map_zero,Prod.fst_zero,Prod.snd_zero,h.initial]
  let v := velocities (E := E) A x (L w).1
  change motionLinear (E := E) D (x,0) (v,(L w).2) = _
  rw [show (v,(L w).2) = (v,0) + (0,(L w).2) by simp,map_add,k.horizontal]
  rfl


end AncientKRF.Sphere.Dolbeault
end
