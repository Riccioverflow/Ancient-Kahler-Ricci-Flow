import KRFRank.OneDerivative
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # The metric projection onto the span of all maximal lines -/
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

def maxSpan (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ) (x : M) :
    Submodule ℝ (TangentSpace I x) := Submodule.span ℝ {v | MaxLine g J v c}

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

section
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_max_projection (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ) (x : M) :
    ∃ A : TangentSpace I x →ₗ[ℝ] TangentSpace I x, ∀ w, A w ∈ maxSpan g J c x ∧
      ∀ z ∈ maxSpan g J c x, g.inner x (A w) z = g.inner x w z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let W := maxSpan g J c x
  refine ⟨W.starProjection.toLinearMap,fun w => ⟨W.starProjection_apply_mem _,?_⟩⟩
  intro z hz
  have hh : g.inner x (w - W.starProjection w) z = 0 := W.starProjection_inner_eq_zero w z hz
  rw [map_sub,sub_apply,sub_eq_zero] at hh
  exact hh.symm
end

def maxProjection (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x := (exists_max_projection g J c x).choose

theorem maxProjection_spec (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ) (x : M)
    (w : TangentSpace I x) :
    maxProjection g J c x w ∈ maxSpan g J c x ∧
    ∀ z ∈ maxSpan g J c x, g.inner x (maxProjection g J c x w) z = g.inner x w z :=
  (exists_max_projection g J c x).choose_spec w

theorem maxProjection_unique (hv : v ∈ maxSpan g J c x)
    (he : ∀ z ∈ maxSpan g J c x, g.inner x v z = g.inner x u z) :
    maxProjection g J c x u = v := by
  obtain ⟨hm,ha⟩ := maxProjection_spec g J c x u
  by_contra hn
  have hp := g.pos x _ (sub_ne_zero.mpr hn)
  have hz := (maxSpan g J c x).sub_mem hm hv
  rw [map_sub (g.inner x),sub_apply,ha _ hz,he _ hz,sub_self] at hp
  exact lt_irrefl _ hp

theorem maxProjection_self (hu : MaxLine g J u c) :
    maxProjection g J c x u = u :=
  maxProjection_unique (Submodule.subset_span hu) (fun _ _ => rfl)

theorem maxProjection_symm (u v : TangentSpace I x) :
    g.inner x (maxProjection g J c x u) v = g.inner x (maxProjection g J c x v) u := by
  obtain ⟨ha,hb⟩ := maxProjection_spec g J c x u
  obtain ⟨hc,hd⟩ := maxProjection_spec g J c x v
  rw [g.symm,← hd _ ha,g.symm, hb _ hc,g.symm]

end AncientKRF.TwoPlanes
end
