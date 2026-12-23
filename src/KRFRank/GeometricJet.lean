import KRFRank.RaisedAction

/-! # Pointwise holonomy criteria for vanishing of the covariant derivative of curvature -/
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

def curvatureAction (hk : IsKahler g J) (x : M) (a b : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  raisedAction (x := x) (J := J) g (hk.identities x) (paperRm_smul g x) a b

theorem curvatureAction_inner (hk : IsKahler g J) (a b z w : Vx) :
    g.inner x w (curvatureAction hk x a b z) = T a b z w :=
  inner_raised (hk.identities x) (paperRm_smul g x) a b z w

theorem curvatureAction_eq (hk : IsKahler g J) (a b z : Vx) :
    curvatureAction hk x a b z = -K a b z := by
  apply inner_ext g
  intro w
  rw [map_neg,inner_operator,neg_neg,curvatureAction_inner]

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

def covariantAction (hk : IsKahler g J) (x : M) (p a b : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  raisedAction (x := x) (J := J) g (derivative_identities hk p) (dRm_smul g x p) a b

theorem covariantAction_inner (hk : IsKahler g J) (p a b z w : Vx) :
    g.inner x w (covariantAction hk x p a b z) = D p a b z w :=
  inner_raised (derivative_identities hk p) (dRm_smul g x p) a b z w

theorem covariantAction_jet (hk : IsKahler g J) (x : M) :
    KahlerJet (J x).toContinuousLinearMap (covariantAction hk x) := by
  refine ⟨fun p => kahler_raised (derivative_identities hk p) (dRm_smul g x p) hk,?_⟩
  intro p a b
  ext z
  apply inner_ext g
  intro w
  simp only [add_apply,map_add,zero_apply,map_zero,covariantAction_inner,dRm_bianchi]

theorem derivative_zero_of_algebra (hk : IsKahler g J)
    {L : Submodule ℝ EndX} (hi : Holonomy.Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L Jx) (hc : ∀ A ∈ L, Jx * A ∈ L) (ht : QuadraticTest L)
    (hd : ∀ p a b, covariantAction hk x p a b ∈ L)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : ∀ A ∈ L, g.inner x v (A u) = 0)
    (p a b z w : Vx) : D p a b z w = 0 := by
  have hs (r c d y t : Vx) :
      g.inner x t (covariantAction hk x r c d y) = -g.inner x y (covariantAction hk x r c d t) :=
    skew_raised (derivative_identities hk r) (dRm_smul g x r) c d y t
  have hh := (covariantAction_jet hk x).vanish (kahler_metric hk x) hi hl hj hc ht hs hd hu hv he p a b
  rw [← covariantAction_inner hk,hh,zero_apply,map_zero]

end AncientKRF.TwoPlanes
end
