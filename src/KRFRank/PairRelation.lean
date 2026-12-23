import KRFRank.PairConjugation

/-! # Comparing two matrix elements on every operator of the algebra -/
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


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction


def RelatedEntries (g : SmoothRiemannianMetric I M) (J : TangentJ I M) {x : M}
    (u v z w : TangentSpace I x) : Prop :=
  ∀ C ∈ pairAlgebra g J x, g.inner x v (C u) = g.inner x w (C z)

variable {z w : TangentSpace I x}

omit [BoundarylessManifold I M] [T2Space M] [I.Boundaryless] in
theorem NullIsometry.related {A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y}
    (h : NullIsometry g J A) (he : RelatedEntries g J u v z w) :
    RelatedEntries g J (x := y) (A u) (A v) (A z) (A w) := by
  intro D hd
  have hv := he _ (h.pullback hd)
  have heq (a b : TangentSpace I x) :
      g.inner x b (carry A.symm D a) = g.inner y (A b) (D (A a)) := by
    rw [← h.inner]
    change g.inner y (A b) (A (A.symm (D (A a)))) = _
    rw [A.apply_symm_apply]
  rwa [heq,heq] at hv

variable {U V Z W : ∀ s, TangentSpace I (γ s)}

omit [BoundarylessManifold I M] in
theorem HorizontalPairs.related [CompactSpace M] (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ)
    (hU : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ U s)
    (hV : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ V s)
    (hZ : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ Z s)
    (hW : ∀ s ∈ Icc (0:ℝ) 1, Stationary g γ W s)
    (he : RelatedEntries g J (x := γ 0) (U 0) (V 0) (Z 0) (W 0)) (t : ℝ) (ht : t ∈ Icc 0 1) :
    RelatedEntries g J (x := γ t) (U t) (V t) (Z t) (W t) := by
  rcases ht.1.eq_or_lt with rfl | hp
  · exact he
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) ht.2
  rw [stationary_endpoint hγ hp U (fun _ hr => hU _ (hsub hr)),
    stationary_endpoint hγ hp V (fun _ hr => hV _ (hsub hr)),
    stationary_endpoint hγ hp Z (fun _ hr => hZ _ (hsub hr)),
    stationary_endpoint hγ hp W (fun _ hr => hW _ (hsub hr))]
  exact (h.isometry hk hγ hp).related he


end AncientKRF.TwoPlanes
end
