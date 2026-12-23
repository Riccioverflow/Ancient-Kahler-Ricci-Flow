import KRFRank.MaximumFamily
import KRFRank.MixedBianchi

/-! # Transport of three arguments on a maximal complex line -/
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

theorem MaxLine.third (hu : MaxLine g J u c) (w : TangentSpace I x) :
    T u (j u) u w = c * g.inner x (j u) w := by
  have hh := hu.mixed_J w
  change T u (j u) (j u) (j w) = _ at hh
  rwa [(hu.kahler.identities x).last_invariant] at hh

theorem MaxLine.metric_third (hu : MaxLine g J u c) (w : TangentSpace I x) :
    metricRm04 g x (vec4 u (j u) u w) = -(c * g.inner x (j u) w) := by
  rw [← hu.third]
  change metricRm04 g x (vec4 u (j u) u w) = - - metricRm04 g x (vec4 u (j u) u w)
  rw [neg_neg]

def threeSlots (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ)
    (x : M) (v : Fin 4 → TangentSpace I x) : Prop :=
  ∃ u w, MaxLine g J u c ∧ v = vec4 u (J x u) u w

variable [CompactSpace M] [ConnectedSpace M]

theorem MaxFamily.three (h : MaxFamily g J c) :
    TransportedSlots g (threeSlots g J c) (metricRm04 g) := by
  rintro γ hγ _ ⟨u,w,hu,rfl⟩
  obtain ⟨U,hu',hU,hJ⟩ := transport_line_on h.kahler hγ zero_lt_one u
  obtain ⟨W,hw,hW,_⟩ := transport_line_on h.kahler hγ zero_lt_one w
  let V := ![U,fun t => J (γ t) (U t),U,W]
  have he (r : ℝ) : (fun i => V i r) = vec4 (I := I) (U r) (J (γ r) (U r)) (U r) (W r) := by
    funext i; fin_cases i <;> rfl
  refine ⟨V,by rw [he,hu',hw],?_,?_⟩
  · intro i; fin_cases i <;> first | exact hU | exact hJ | exact hW
  intro t ht
  have ht' := h.transport hγ hU (by rwa [hu']) t ht
  rw [he]
  refine ⟨⟨_,_,ht',rfl⟩,?_⟩
  rw [ht'.metric_third,hu.metric_third,Stationary.inner_const hγ hJ hW t ht,hu',hw]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem MaxFamily.three_derivative (h : MaxFamily g J c) (hu : MaxLine g J u c)
    (p w : TangentSpace I x) : D p u (j u) u w = 0 :=
  h.three.derivative (z := vec4 u (j u) u w) ⟨u,w,hu,rfl⟩ p

end AncientKRF.TwoPlanes
end
