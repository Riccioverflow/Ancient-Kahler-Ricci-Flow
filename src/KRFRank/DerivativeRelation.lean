import KRFRank.PairRelation
import KRFRank.DerivativePaper
import KRFRank.TransportedSlots

/-! # Identities on curvature matrix entries differentiate in the same algebra -/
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

theorem HorizontalPairs.derivative_related (h : HorizontalPairs g (nullPairs g J))
    (hk : IsKahler g J) (ha : ∀ (y : M) c d, curvatureAction hk y c d ∈ pairAlgebra g J y)
    (he : RelatedEntries g J u v z w) (p a b : Vx) :
    D p a b u v = D p a b z w := by
  obtain ⟨γ,hγ,rfl,hp⟩ := curve_with_velocity g x p
  change mfderiv Iᵣ I γ 0 (1:ℝ) = p at hp
  subst p
  obtain ⟨A,h₁,hA,_⟩ := transport_line_on hk hγ zero_lt_one a
  obtain ⟨B,h₂,hB,_⟩ := transport_line_on hk hγ zero_lt_one b
  obtain ⟨U,hu,hU,_⟩ := transport_line_on hk hγ zero_lt_one u
  obtain ⟨V,hv,hV,_⟩ := transport_line_on hk hγ zero_lt_one v
  obtain ⟨Z,hz,hZ,_⟩ := transport_line_on hk hγ zero_lt_one z
  obtain ⟨W,hw,hW,_⟩ := transport_line_on hk hγ zero_lt_one w
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hh := derivative_paper hγ (hA _ h₀) (hB _ h₀) (hU _ h₀) (hV _ h₀)
  have hh' := derivative_paper hγ (hA _ h₀) (hB _ h₀) (hZ _ h₀) (hW _ h₀)
  rw [h₁,h₂,hu,hv] at hh
  rw [h₁,h₂,hz,hw] at hh'
  have hrel : RelatedEntries g J (x := γ 0) (U 0) (V 0) (Z 0) (W 0) := by
    rwa [hu,hv,hz,hw]
  have heq (t) (ht : t ∈ Icc (0:ℝ) 1) :
      paperRm g (γ t) (A t) (B t) (U t) (V t) = paperRm g (γ t) (A t) (B t) (Z t) (W t) := by
    have hq := h.related hk hγ hU hV hZ hW hrel t ht _ (ha _ (A t) (B t))
    rwa [curvatureAction_inner,curvatureAction_inner] at hq
  apply neg_injective
  exact (uniqueDiffOn_Icc zero_lt_one (0:ℝ) h₀).eq_deriv _ hh.hasDerivWithinAt
    (hh'.hasDerivWithinAt.congr heq (heq 0 h₀))


end AncientKRF.TwoPlanes
end
