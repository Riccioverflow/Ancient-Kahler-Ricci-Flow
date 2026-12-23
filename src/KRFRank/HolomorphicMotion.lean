import KRFRank.DominatedFactor

/-! # Holomorphic motions applied to an immersed parametrization -/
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

structure ImmersedChart (J : TangentJ I₁ M) (c : ℂ → M) : Prop where
  regular : ContMDiff I₂ I₁ ∞ c
  complex : ∀ (z v : ℂ), mfderiv I₂ I₁ c z (Complex.I * v) = J (c z) (mfderiv I₂ I₁ c z v)
  inj : ∀ z, Injective (mfderiv I₂ I₁ c z)

def ImmersedSphere (J : TangentJ I₁ M) : Prop :=
  ∃ c d, ImmersedChart J c ∧ ImmersedChart J d ∧ ∀ z, z ≠ 0 → d z = c (invChart z)

def motionLinear (A : M × F → M) (x : M × F) : E × F →L[ℝ] E :=
  mfderiv I₇ I₁ A x

structure Motion (J : TangentJ I₁ M) (A : M × F → M) : Prop where
  regular : ContMDiff I₇ I₁ ∞ A
  initial : ∀ x, A (x,0) = x
  complex : ∀ x (v : E × F), motionLinear (E := E) A x (J x.1 v.1, Complex.I • v.2) =
    J (A x) (motionLinear (E := E) A x v)

def velocities (A : M × F → M) (x : M) : F →L[ℝ] E :=
  (motionLinear (E := E) A (x,0)).comp (ContinuousLinearMap.inr ℝ E F)

theorem Motion.horizontal (h : Motion J A) (x : M) (u : E) :
    motionLinear (E := E) A (x,0) (u,0) = u := by
  have he : A ∘ (fun x : M => (id x,(0 : F))) = id := funext h.initial
  have hh := congrArg (fun b : M → M => mfderiv I₁ I₁ b x u) he
  rw [mfderiv_comp_apply x (h.regular.mdifferentiableAt (by decide))
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const),
    mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const,mfderiv_const,mfderiv_id] at hh
  exact hh

def moveChart (A : M × F → M) (c : ℂ → M) (x : Space F) := A (c x.1,x.2)

theorem Motion.move_derivative (h : Motion J A) (hc : ImmersedChart J c) (x v : Space F) :
    sprayLinear (E := E) (moveChart A c) x v =
    motionLinear (E := E) A (c x.1,x.2) (mfderiv I₂ I₁ c x.1 v.1,v.2) := by
  let f := ContinuousLinearMap.fst ℝ ℂ F
  let g := ContinuousLinearMap.snd ℝ ℂ F
  have hf := (f.differentiableAt (x := x)).mdifferentiableAt
  have hg := (g.differentiableAt (x := x)).mdifferentiableAt
  have hd := hc.regular.mdifferentiable (by decide) (f x)
  let j := fun y : Space F => ((c ∘ f) y,g y)
  have hj : MDifferentiableAt I₃ I₇ j x := (hd.comp x hf).prodMk hg
  change mfderiv I₃ I₁ (A ∘ j) x v = _
  rw [mfderiv_comp_apply x (h.regular.mdifferentiableAt (by decide)) hj]
  have hh : mfderiv I₃ I₇ j x v = (mfderiv I₂ I₁ c x.1 v.1,v.2) := by
    unfold j
    rw [mfderiv_prodMk (hd.comp x hf) hg,mfderiv_comp x hd hf,
      mfderiv_eq_fderiv,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv]
    rfl
  rw [hh]
  rfl

theorem Motion.chart (h : Motion J A) (hc : ImmersedChart J c)
    (hv : ∀ x, Surjective (velocities (E := E) A x)) :
    DominatingChart J (moveChart A c) := by
  have hd := h.move_derivative hc
  refine ⟨h.regular.comp ((hc.regular.comp (ContinuousLinearMap.fst ℝ ℂ F).contDiff.contMDiff).prodMk
    (ContinuousLinearMap.snd ℝ ℂ F).contDiff.contMDiff),?_,?_,?_⟩
  · intro x v
    let R : E →ₗ[ℝ] E := J (moveChart A c x)
    change sprayLinear (E := E) (moveChart A c) x (standard v) =
      R (sprayLinear (E := E) (moveChart A c) x v)
    rw [hd,hd]
    refine Eq.trans ?_ (h.complex (c x.1,x.2) (mfderiv I₂ I₁ c x.1 v.1,v.2))
    exact congrArg (fun a => motionLinear (E := E) A (c x.1,x.2) (a,Complex.I • v.2))
      (hc.complex x.1 v.1)
  · intro z u
    obtain ⟨w,hw⟩ := hv (c z) u
    refine ⟨w,?_⟩
    rw [vert_apply,hd]
    simp only [map_zero]
    exact hw
  intro z u v huv
  dsimp only at huv
  rw [hd,hd,h.horizontal,h.horizontal] at huv
  exact hc.inj z huv


end AncientKRF.Sphere.Dolbeault
end
