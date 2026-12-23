import KRFRank.AnnihilatorExtension
import KRFRank.NullCommutator

/-! # Curvature endomorphisms belong to the algebra of the null bisections -/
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

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
    [T2Space (TangentBundle I M)]

theorem HorizontalPairs.curvature_normalizes (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) {L : EndX}
    (hl : ∀ u v, bisec T (j) u v = 0 → g.inner x v (L u) = 0)
    (hn : bisec T (j) u v = 0) (a b : Vx) :
    g.inner x v (curvatureAction hk x a b (L u)) =
      g.inner x v (L (curvatureAction hk x a b u)) := by
  obtain ⟨B,h₁,h₂⟩ := h.extend_annihilator hk hl
  have he := h.commutator hk h₂ hn a b
  dsimp only at he
  rw [h₁,h₁,g.symm x _ (L u)] at he
  rw [curvatureAction_inner,(hk.identities x).pair a b,(hk.identities x).skew (L u),
    (hk.identities x).pair v,← curvatureAction_inner hk,curvatureAction_eq,curvatureAction_eq,
    map_neg,neg_neg,map_neg,map_neg]
  linarith only [he]

variable {F : AncientFlow I M} {t : ℝ}

theorem curvature_member (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (x : M) (a b : TangentSpace I x) :
    curvatureAction (hk t ht.le) x a b ∈ pairAlgebra (F.S.metric t) J x := by
  have ha := curvature_annihilates hk hb ht x a b
  refine ⟨ha,fun L hL => annihilator_bracket ha hL ?_⟩
  intro u v hn
  exact (horizontal_nullPairs hk hb ht).curvature_normalizes (hk t ht.le) hL.2 hn a b


end AncientKRF.TwoPlanes
end
