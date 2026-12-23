import KRFRank.MinimalPositive
import KRFRank.FormClosed
import DifferentialGeometry.Geometry.Metric.RicciSoliton.WeightedRicci

/-! # Bisectional curvature and the variation of Ricci along the gradient -/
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


variable {f : C^∞⟮I,M;ℝ⟯} {σ : ℝ}

local notation "T" => paperRm g x
local notation "G" => gradientFun g f x
local notation "ρ" => dRic g x

omit [BoundarylessManifold I M]

theorem soliton_dRic_comm (hs : gradientRicciSoliton g f σ) (a b c : TangentSpace I x) :
    ρ a b c - ρ b a c = T b a c (G) := by
  have hx (a b c : TangentSpace I x) :
      metricNabla0S g (HessField g f) x (vec3 a b c) = -ρ a b c := by
    have he := gradientRicciSoliton_nablaHess_eq_neg_nablaRic hs
    exact congrArg (fun L => L x (vec3 (I := I) a b c)) he
  have hh := third_diff g f x b a c
  rw [hx,hx] at hh
  linarith only [hh]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem dRic_turn (hk : IsKahler g J) (hc : RiemannianMetricComplete g) (a v : TangentSpace I x) :
    ρ a (J x v) (J x v) = ρ a v v := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [dRic_complex hk hc e he,dRic_complex hk hc e he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk.square,dRm_neg₂,dRm_skew g x a (J x v),neg_neg]

theorem soliton_dRic (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f σ) (a v : TangentSpace I x) :
    ρ a v v = linePart T (J x) v v a (G) := by
  have h₁ := soliton_dRic_comm hs a v v
  have h₂ := soliton_dRic_comm hs a (J x v) (J x v)
  rw [dRic_symmetric g x v] at h₁
  rw [dRic_turn hk hc,dRic_symmetric g x (J x v),(hk.identities x).moveJ,
    (hk.identities x).moveJ_last,neg_neg] at h₂
  unfold linePart
  linarith only [dRic_closed hk hc x a v,h₁,h₂]

theorem soliton_gradient_ricci (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f σ) (v : TangentSpace I x) :
    ρ (G) v v = bisec T (J x) v (G) := by
  rw [soliton_dRic hk hc hs,(hk.identities x).b_sectional]
  rfl

theorem strict_gradient_ricci (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f σ) (hb : StrictBK g J) (ha : (G) ≠ 0) (hv : v ≠ 0) :
    0 < ρ (G) v v := by
  rw [soliton_gradient_ricci hk hc hs]
  exact hb _ _ _ hv ha


end AncientKRF.TwoPlanes
end
