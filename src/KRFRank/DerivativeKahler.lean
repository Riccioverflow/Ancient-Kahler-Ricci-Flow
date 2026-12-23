import KRFRank.DerivativePaper

/-! # The covariant derivative at a fixed tangent vector has Kähler curvature symmetries -/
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

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem derivative_identities (hk : IsKahler g J) (p : TangentSpace I x) :
    KahlerIdentities (D p) (j) := by
  refine ⟨hk.square x,dRm_add g x p,dRm_skew g x p,dRm_pair g x p,?_,?_⟩
  all_goals
    intro a b z w
    obtain ⟨γ,hγ,rfl,hp⟩ := curve_with_velocity g x p
    change mfderiv Iᵣ I γ 0 (1:ℝ) = p at hp
    subst p
    obtain ⟨A,rfl,hA,hA'⟩ := transport_line_on hk hγ zero_lt_one a
    obtain ⟨B,rfl,hB,hB'⟩ := transport_line_on hk hγ zero_lt_one b
    obtain ⟨Z,rfl,hZ,_⟩ := transport_line_on hk hγ zero_lt_one z
    obtain ⟨W,rfl,hW,_⟩ := transport_line_on hk hγ zero_lt_one w
    have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
    have dh := derivative_paper hγ (hA _ h₀) (hB _ h₀) (hZ _ h₀) (hW _ h₀)
  · have dh' := derivative_paper hγ (hB _ h₀) (hZ _ h₀) (hA _ h₀) (hW _ h₀)
    have dh'' := derivative_paper hγ (hZ _ h₀) (hA _ h₀) (hB _ h₀) (hW _ h₀)
    have he := ((dh.add dh').add dh'').unique <|
      (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq <|
        Eventually.of_forall fun t => (hk.identities (γ t)).cyclic _ _ _ _
    linarith only [he]
  have dh' := derivative_paper hγ (hA' _ h₀) (hB' _ h₀) (hZ _ h₀) (hW _ h₀)
  exact neg_injective (dh'.unique (dh.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (hk.identities (γ t)).invariant _ _ _ _)))

end AncientKRF.TwoPlanes
end
