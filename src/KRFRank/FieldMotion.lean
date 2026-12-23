import KRFRank.ComplexFlow
import KRFRank.MovableSphere

/-! # Spanning by complete holomorphic fields suffices for a dominating family -/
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

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M}

def SpanningFields (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M) : Prop :=
  ∀ (x : M) (v : TangentSpace I₁ x), ∃ X : SmoothField I₁ M, HolField g J X ∧ X x = v

theorem SpanningFields.movable (hk : IsKahler g J) (h : SpanningFields g J) : Movable J := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro x v
  obtain ⟨X,hX,hv⟩ := h x v
  refine ⟨complexFlow hk X,⟨complexFlow_regular hk X,complexFlow_zero hk X,?_⟩,
    (hX.complex_generator hk x).trans hv⟩
  intro z u
  exact hX.complex_linear hk z u.1 u.2

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] {K : TangentJ (𝓡 n) N}
  {G : SmoothRiemannianMetric (𝓡 n) N}

theorem SpanningFields.dominated (hk : IsKahler G K) (h : SpanningFields G K)
    (hc : ImmersedSphere K) : Backward.DominatedSphere K :=
  (h.movable hk).dominated hc


end AncientKRF.Sphere.Dolbeault
end
