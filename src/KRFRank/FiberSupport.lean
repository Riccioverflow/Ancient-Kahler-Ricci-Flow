import KRFRank.HorizontalProjection

/-! # The maximum of a quadratic form on each fiber of a compact horizontal set -/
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


def fiberSupport (S : Set TM) (B : B₂) (x : M) : ℝ :=
  sSup (formOn B '' (S ∩ {q | q.proj = x}))

namespace HorizontalSet

omit [BoundarylessManifold I M] [CompleteSpace E]

omit [I.Boundaryless] in
theorem bound (h : HorizontalSet g S) (B : B₂) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ S, |formOn B p| ≤ R := by
  have hc : Continuous (formOn B) := continuous_test_form B
  obtain ⟨R,hR⟩ := (h.compact.image hc.abs).bddAbove
  exact ⟨max R 0,le_max_right _ _,fun p hp =>
    (hR (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩

omit [I.Boundaryless] in
theorem le_support (h : HorizontalSet g S) (B : B₂) {p : TM} (hp : p ∈ S) :
    formOn B p ≤ fiberSupport S B p.proj := by
  obtain ⟨R,_,hR⟩ := h.bound B
  refine le_csSup ⟨R,?_⟩ ⟨p,⟨hp,rfl⟩,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (le_abs_self _).trans (hR q hq.1)

theorem support_attained [ConnectedSpace M] [CompactSpace M] (h : HorizontalSet g S) (B : B₂)
    (x : M) : ∃ u : TangentSpace I x, (⟨x,u⟩ : TM) ∈ S ∧
      formOn B ⟨x,u⟩ = fiberSupport S B x := by
  let A := S ∩ {q | q.proj = x}
  obtain ⟨p,hp,hx⟩ := h.projects x
  have hc : IsCompact A := h.compact.inter_right
    (isClosed_eq (FiberBundle.continuous_proj E (TangentSpace I)) continuous_const)
  have hf : Continuous (formOn B) := continuous_test_form B
  obtain ⟨⟨y,u⟩,hy,hm⟩ := hc.exists_isMaxOn ⟨p,hp,hx⟩ hf.continuousOn
  have he : y = x := hy.2
  subst y
  refine ⟨u,hy.1,le_antisymm (h.le_support B hy.1) (csSup_le ⟨_,mem_image_of_mem _ hy⟩ ?_)⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hm hq

end HorizontalSet

end AncientKRF.TwoPlanes
end
