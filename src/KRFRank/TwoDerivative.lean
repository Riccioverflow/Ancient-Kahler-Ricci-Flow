import KRFRank.NullDerivative
import KRFRank.MaximalSpanning
import KRFRank.DerivativeTransverse

/-! # The covariant derivative annihilates a maximizing bivector -/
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

variable [CompactSpace M] [ConnectedSpace M]
variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

namespace MaxFamily
variable (h : MaxFamily g J c) (hu : MaxLine g J u c)
include h hu

theorem row_derivative (p v w : TangentSpace I x) :
    D p u (j u) v (j w) = 0 := by
  have k := derivative_identities h.kahler p
  let L := k.bisectionRow (dRm_smul g x p) u
  have hs (a b) : L a b = L b a := k.bisectionRow_symm (dRm_smul g x p) u a b
  have hz (a b) (hn : ∀ y, bisec T (j) u y = 0 → L a y = 0) : L a b = 0 := by
    refine h.linear_test hu (L a) ?_ ?_ ?_ hn b
    · rw [hs]
      exact h.three_derivative hu p _
    · rw [hs]
      exact (k.bisectionRow_J (dRm_smul g x p) u u a).trans
        (by change -D p u (j u) u (j (j a)) = 0
            rw [h.three_derivative hu,neg_zero])
    intro z hv ho hi
    rw [hs]
    exact h.derivative_transverse hu hv ho hi p a
  apply hz v w
  intro y hy
  rw [hs]
  exact hz y v (fun _ he => h.null_pair_derivative hu hy he p)

theorem two_derivative (p v w : TangentSpace I x) :
    D p u (j u) v w = 0 := by
  have he := h.row_derivative hu p v (j w)
  rw [h.kahler.square,(derivative_identities h.kahler p).neg₄,neg_eq_zero] at he
  exact he

end MaxFamily

end AncientKRF.TwoPlanes
end
