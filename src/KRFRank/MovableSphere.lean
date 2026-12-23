import KRFRank.MotionOpen
import KRFRank.MotionSpan

/-! # Tangent spanning complex motions give dominating families on compact targets -/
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

def Movable (J : TangentJ I₁ M) : Prop :=
  ∀ (p : M) (v : E), ∃ A : M × ℂ → M, Motion J A ∧ velocities (E := E) A p 1 = v

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]

theorem Movable.local_span (h : Movable J) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ Attainable J (fun x _ => x ∈ U) := by
  have hm (v : E) : Attainable J (fun x w => x = p ∧ w = v) := by
    obtain ⟨A,ha,hv⟩ := h p v
    refine ⟨ℂ,inferInstance,inferInstance,inferInstance,A,ha,?_⟩
    rintro x w ⟨rfl,rfl⟩
    exact ⟨1,hv⟩
  obtain ⟨F,n,g,d,A,ha,hv⟩ := Attainable.fiber p hm
  let : CompleteSpace F := FiniteDimensional.completeSpace ℝ _
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ _
  exact ⟨_,ha.open_velocities,fun w => hv p w rfl,F,n,g,d,A,ha,fun _ w hx => hx w⟩

theorem Movable.global_span [CompactSpace M] (h : Movable J) :
    Attainable J (fun _ _ => True) := by
  choose U ho hp hv using h.local_span
  have hc : (univ : Set M) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hp x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  refine (Attainable.finite (fun i x _ => x ∈ U i) hv s).mono ?_
  intro x _ _
  obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨i,hi,hx⟩

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] {K : TangentJ (𝓡 n) N}

theorem Movable.dominated (h : Movable K) (hs : ImmersedSphere K) :
    Backward.DominatedSphere K := by
  obtain ⟨c,d,hc,hd,he⟩ := hs
  obtain ⟨F,nF,g,df,A,ha,hv⟩ := h.global_span
  have hs : ∀ p, Surjective (velocities (E := EuclideanSpace ℝ (Fin n)) A p) :=
    fun p u => hv p u trivial
  refine ⟨F,nF,g,df,_,_,ha.chart hc hs,ha.chart hd hs,?_⟩
  intro z hz w
  exact congrArg (fun a => A (a,w)) (he z hz)


end AncientKRF.Sphere.Dolbeault
end
