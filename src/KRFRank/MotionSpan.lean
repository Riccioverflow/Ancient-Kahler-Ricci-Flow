import KRFRank.ComposeMotion

/-! # Finite sets of prescribed velocities in a single holomorphic motion -/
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

/-- A finite dimensional family realizing all specified tangent vectors. -/
def Attainable (J : TangentJ I₁ M) (P : M → E → Prop) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : FiniteDimensional ℝ F) (A : M × F → M), Motion J A ∧
      ∀ x v, P x v → ∃ w, velocities (E := E) A x w = v

theorem Motion.stationary (J : TangentJ I₁ M) : Motion J (@Prod.fst M ℂ) := by
  refine ⟨contMDiff_fst,fun _ => rfl,?_⟩
  intro x v
  unfold motionLinear
  rw [mfderiv_fst]
  rfl

variable {P Q : M → E → Prop}

theorem Attainable.mono (h : Attainable J P) (k : ∀ x v, Q x v → P x v) :
    Attainable J Q := by
  obtain ⟨F,n,g,f,A,ha,hv⟩ := h
  exact ⟨F,n,g,f,A,ha,fun x v h => hv x v (k x v h)⟩

theorem Attainable.union (h : Attainable J P) (k : Attainable J Q) :
    Attainable J (fun x v => P x v ∨ Q x v) := by
  obtain ⟨F,_,_,_,A,ha,hv⟩ := h
  obtain ⟨G,_,_,_,D,hd,hw⟩ := k
  let L := WithLp.prodContinuousLinearEquiv 2 ℂ F G
  let : FiniteDimensional ℝ (WithLp 2 (F × G)) :=
    Module.Finite.of_surjective ((L.symm.toContinuousLinearMap.restrictScalars ℝ).toLinearMap)
      L.symm.surjective
  refine ⟨WithLp 2 (F × G),inferInstance,inferInstance,inferInstance,_,ha.compose hd L,?_⟩
  intro x v h
  rcases h with h | h
  · obtain ⟨a,rfl⟩ := hv x v h
    refine ⟨L.symm (a,0),?_⟩
    simp [ha.compose_velocities hd L]
  obtain ⟨b,rfl⟩ := hw x v h
  refine ⟨L.symm (0,b),?_⟩
  simp [ha.compose_velocities hd L]

theorem Attainable.finite {ι : Type*} (R : ι → M → E → Prop)
    (h : ∀ i, Attainable J (R i)) (s : Finset ι) :
    Attainable J (fun x v => ∃ i ∈ s, R i x v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨ℂ,inferInstance,inferInstance,inferInstance,_,Motion.stationary J,by simp⟩
  | insert a s _ ih =>
    refine ((h a).union ih).mono ?_
    rintro x v ⟨i,hi,hr⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact .inl hr
    exact .inr ⟨i,hi,hr⟩

theorem Attainable.fiber [FiniteDimensional ℝ E] (p : M)
    (h : ∀ v : E, Attainable J (fun x w => x = p ∧ w = v)) :
    Attainable J (fun x _ => x = p) := by
  let b := Module.finBasis ℝ E
  obtain ⟨F,n,g,d,A,ha,hv⟩ := Attainable.finite (J := J)
    (fun i x w => x = p ∧ w = b i) (fun i => h (b i)) Finset.univ
  refine ⟨F,n,g,d,A,ha,?_⟩
  intro x v hx
  subst x
  let T := (velocities (E := E) A p).toLinearMap
  have hh : LinearMap.range T = ⊤ := by
    refine top_unique (b.span_eq.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨i,rfl⟩
    exact hv p (b i) ⟨i,Finset.mem_univ _,rfl,rfl⟩
  exact LinearMap.range_eq_top.mp hh v


end AncientKRF.Sphere.Dolbeault
end
