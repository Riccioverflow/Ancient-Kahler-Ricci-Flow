import KRFRank.DerivativeMember

/-! # Orthogonal projections whose mixed bisections vanish -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

open Holonomy
open DifferentialGeometry.Geometry.Metric
local notation "Vx" => TangentSpace I x
local notation "EndX" => TangentSpace I x →L[ℝ] TangentSpace I x
local notation "Jx" => LinearMap.toContinuousLinearMap (J x)
variable {U : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ}

variable {P Q : TangentSpace I x →L[ℝ] TangentSpace I x}

structure NullBlock (g : SmoothRiemannianMetric I M) (J : TangentJ I M)
    {x : M} (P : TangentSpace I x →L[ℝ] TangentSpace I x) : Prop where
  symm : ∀ u v, g.inner x (P u) v = g.inner x u (P v)
  idem : ∀ u, P (P u) = P u
  mixed : ∀ u v, bisec (paperRm g x) (J x) (P u) (v - P v) = 0

section
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem exists_projector (g : SmoothRiemannianMetric I M) (W : Submodule ℝ Vx) :
    ∃ A : Vx →ₗ[ℝ] Vx, ∀ w, A w ∈ W ∧ ∀ z ∈ W, g.inner x (A w) z = g.inner x w z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  refine ⟨W.starProjection.toLinearMap,fun w => ⟨W.starProjection_apply_mem _,?_⟩⟩
  intro z hz
  have hh : g.inner x (w - W.starProjection w) z = 0 := W.starProjection_inner_eq_zero w z hz
  rw [map_sub,sub_apply,sub_eq_zero] at hh
  exact hh.symm
end

theorem nullBlock_of_invariant (hk : IsKahler g J)
    (ha : ∀ a b : Vx, curvatureAction hk x a b ∈ pairAlgebra g J x)
    {W : Submodule ℝ Vx} (hi : Invariant (pairAlgebra g J x) W) :
    ∃ P : EndX, NullBlock g J (x := x) P ∧ ∀ w : Vx, P w = w ↔ w ∈ W := by
  obtain ⟨L,hL⟩ := exists_projector g W
  let P := L.toContinuousLinearMap
  have he (w : Vx) : P w = w ↔ w ∈ W := by
    change L w = w ↔ _
    refine ⟨fun h => h ▸ (hL w).1,fun hw => ?_⟩
    by_contra hn
    have hp := g.pos x _ (sub_ne_zero.mpr hn)
    rw [map_sub (g.inner x),sub_apply,(hL w).2 _ (W.sub_mem (hL w).1 hw),sub_self] at hp
    exact lt_irrefl _ hp
  refine ⟨P,⟨?_,fun w => (he _).mpr (hL w).1,?_⟩,he⟩
  · intro u v
    change g.inner x (L u) v = g.inner x u (L v)
    rw [g.symm,← (hL v).2 _ (hL u).1,g.symm,(hL u).2 _ (hL v).1]
  intro u v
  have hz (A : EndX) (hA : A ∈ pairAlgebra g J x) :
      g.inner x (v - P v) (A (P u)) = 0 := by
    rw [map_sub,sub_apply,sub_eq_zero]
    exact ((hL v).2 _ (hi A hA _ (hL u).1)).symm
  have ht := normalPart_turn (annihilator_complex g J x) (annihilator_turn hk x)
  rw [(hk.identities x).b_sectional,← curvatureAction_inner hk,← curvatureAction_inner hk,
    hz _ (ha _ _),zero_add]
  have h := hz _ (ht _ (ha (P u) (j (v - P v))))
  change g.inner x (v - P v) (j (curvatureAction hk x (P u) (j (v - P v)) (P u))) = 0 at h
  rw [← hk.orthogonal x,hk.square,map_neg,neg_eq_zero] at h
  exact h


end AncientKRF.TwoPlanes
end
