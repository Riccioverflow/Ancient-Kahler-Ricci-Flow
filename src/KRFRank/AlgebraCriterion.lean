import KRFRank.GeometricJet
import KRFRank.Holomorphic
import KRFRank.NullReaction

/-! # In positive Ricci directions the curvature itself supplies the quadratic test -/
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

variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

theorem quadratic_of_positive_ricci (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hr : ∀ w : Vx, w ≠ 0 → 0 < ricciTensor (F.S.metric t) x w w)
    {L : Submodule ℝ EndX} (hc : ∀ A ∈ L, Jx * A ∈ L)
    (ha : ∀ a b, curvatureAction (hk t ht.le) x a b ∈ L) : QuadraticTest L := by
  have he : KahlerAction Jx (curvatureAction (hk t ht.le) x) :=
    kahler_raised ((hk t ht.le).identities x) (paperRm_smul (F.S.metric t) x) (hk t ht.le)
  refine he.test hc ha ?_
  intro z hz hn
  have hp := AncientFlow.positive_bisec_self hk hb ht (hr z hz)
  change curvatureAction (hk t ht.le) x z (j z) z = 0 at hn
  unfold bisec at hp
  rw [← curvatureAction_inner (hk t ht.le),hn,map_zero] at hp
  exact lt_irrefl _ hp

variable [CompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem parallel_at_of_algebra (hk : F.Kahler J) (hb : F.HasBK J) (ht : t < 0)
    (hr : ∀ w : Vx, w ≠ 0 → 0 < ricciTensor (F.S.metric t) x w w)
    {L : Submodule ℝ EndX} (hi : Holonomy.Irreducible L) (hl : CommutatorClosed L)
    (hj : ComplexLinear L Jx) (hc : ∀ A ∈ L, Jx * A ∈ L)
    (ha : ∀ a b, curvatureAction (hk t ht.le) x a b ∈ L)
    (hd : ∀ p a b, covariantAction (hk t ht.le) x p a b ∈ L)
    (hu : u ≠ 0) (hv : v ≠ 0) (he : ∀ A ∈ L, (F.S.metric t).inner x v (A u) = 0)
    (p a b z w : Vx) : dRm (F.S.metric t) x p a b z w = 0 :=
  derivative_zero_of_algebra (hk t ht.le) hi hl hj hc
    (quadratic_of_positive_ricci hk hb ht hr hc ha) hd hu hv he p a b z w

end AncientKRF.TwoPlanes
end
