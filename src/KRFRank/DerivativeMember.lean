import KRFRank.DerivativeRelation
import KRFRank.CurvatureMember

/-! # The covariant derivative lies in the same algebra as curvature -/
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

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem adjoint_witness (g : SmoothRiemannianMetric I M) (L : EndX) (v : Vx) :
    ∃ w : Vx, ∀ z, g.inner x w z = g.inner x v (L z) := by
  let f := (g.inner x v).toLinearMap.comp L.toLinearMap
  refine ⟨(metricFlatMap g x).symm f,fun z => ?_⟩
  rw [metricFlatMap_apply_symm]
  rfl

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem HorizontalPairs.derivative_member (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (ha : ∀ (y : M) c d, curvatureAction hk y c d ∈ pairAlgebra g J y)
    (x : M) (p a b : TangentSpace I x) :
    covariantAction hk x p a b ∈ pairAlgebra g J x := by
  have hd {u v z w : TangentSpace I x} (he : RelatedEntries g J (x := x) u v z w) :
      g.inner x v (covariantAction hk x p a b u) = g.inner x w (covariantAction hk x p a b z) := by
    rw [covariantAction_inner,covariantAction_inner]
    exact h.derivative_related hk ha he p a b
  have h₁ : covariantAction hk x p a b ∈ pairAnnihilator g J x := by
    refine ⟨(kahler_raised (derivative_identities hk p) (dRm_smul g x p) hk).commute a b,?_⟩
    intro u v hn
    have he : RelatedEntries g J (x := x) u v u 0 := by
      intro A hA
      rw [hA.1.2 u v hn,map_zero,zero_apply]
    exact (hd he).trans (by rw [map_zero,zero_apply])
  refine ⟨h₁,fun L hL => annihilator_bracket h₁ hL ?_⟩
  intro u v hn
  obtain ⟨w,hw⟩ := adjoint_witness (x := x) g L v
  have he : RelatedEntries g J (x := x) (L u) v u w := by
    intro A hA
    have h₀ := (hA.2 L hL).2 u v hn
    change g.inner x v (A (L u) - L (A u)) = 0 at h₀
    rw [map_sub,sub_eq_zero] at h₀
    rw [hw,h₀]
  exact (hd he).trans (hw _)

variable [T2Space (TangentBundle I M)] {F : AncientFlow I M} {t : ℝ}

theorem derivative_member (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (x : M) (p a b : TangentSpace I x) :
    covariantAction (hk t ht.le) x p a b ∈ pairAlgebra (F.S.metric t) J x :=
  (horizontal_nullPairs hk hb ht).derivative_member (hk t ht.le)
    (curvature_member hk hb ht) x p a b

theorem parallel_at_of_irreducible (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hr : ∀ w : Vx, w ≠ 0 → 0 < ricciTensor (F.S.metric t) x w w)
    (hi : Holonomy.Irreducible (pairAlgebra (F.S.metric t) J x))
    (hu : u ≠ 0) (hv : v ≠ 0) (hn : bisec (paperRm (F.S.metric t) x) (j) u v = 0)
    (p a b z w : Vx) : dRm (F.S.metric t) x p a b z w = 0 := by
  have hj := annihilator_complex (F.S.metric t) J x
  exact parallel_at_of_algebra hk hb ht hr hi (normalPart_bracket _) (normalPart_complex hj)
    (normalPart_turn hj (annihilator_turn (hk t ht.le) x)) (curvature_member hk hb ht x)
    (derivative_member hk hb ht x) hu hv (fun _ hA => hA.1.2 _ _ hn) p a b z w


end AncientKRF.TwoPlanes
end
