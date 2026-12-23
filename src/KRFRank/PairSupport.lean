import KRFRank.HorizontalPairs

/-! # The maximum of a bilinear form on each fiber of a compact horizontal set -/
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

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}


def pairSupport (S : Set TP) (B : B₂) (x : M) : ℝ :=
  sSup (mixedOn B '' (S ∩ {q | q.proj = x}))

namespace HorizontalPairs

omit [BoundarylessManifold I M] [CompleteSpace E]

omit [I.Boundaryless] in
theorem bound (h : HorizontalPairs g S) (B : B₂) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ S, |mixedOn B p| ≤ R := by
  have hc : Continuous (mixedOn B) := continuous_mixed B
  obtain ⟨R,hR⟩ := (h.compact.image hc.abs).bddAbove
  exact ⟨max R 0,le_max_right _ _,fun p hp =>
    (hR (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩

omit [I.Boundaryless] in
theorem le_support (h : HorizontalPairs g S) (B : B₂) {p : TP} (hp : p ∈ S) :
    mixedOn B p ≤ pairSupport S B p.proj := by
  obtain ⟨R,_,hR⟩ := h.bound B
  refine le_csSup ⟨R,?_⟩ ⟨p,⟨hp,rfl⟩,rfl⟩
  rintro _ ⟨q,hq,rfl⟩
  exact (le_abs_self _).trans (hR q hq.1)

omit [I.Boundaryless] in
theorem support_attained (h : HorizontalPairs g S) (B : B₂)
    (x : M) : ∃ u v : TangentSpace I x, (⟨x,u,v⟩ : TP) ∈ S ∧
      mixedOn B ⟨x,u,v⟩ = pairSupport S B x := by
  let A := S ∩ {q | q.proj = x}
  obtain ⟨p,hp,hx⟩ := h.projects x
  have hc : IsCompact A := h.compact.inter_right
    (isClosed_eq TangentPair.continuous_proj continuous_const)
  have hf : Continuous (mixedOn B) := continuous_mixed B
  obtain ⟨⟨y,u,v⟩,hy,hm⟩ := hc.exists_isMaxOn ⟨p,hp,hx⟩ hf.continuousOn
  have he : y = x := hy.2
  subst y
  refine ⟨u,v,hy.1,le_antisymm (h.le_support B hy.1) (csSup_le ⟨_,mem_image_of_mem _ hy⟩ ?_)⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hm hq

end HorizontalPairs

end AncientKRF.TwoPlanes
end
