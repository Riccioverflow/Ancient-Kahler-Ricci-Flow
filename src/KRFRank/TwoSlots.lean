import KRFRank.TwoDerivative

/-! # The bisectional row is parallel along a transported maximizing direction -/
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

def twoSlots (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (c : ℝ)
    (x : M) (v : Fin 4 → TangentSpace I x) : Prop :=
  ∃ u z w, MaxLine g J u c ∧ v = vec4 u (J x u) z w

namespace MaxFamily
variable (h : MaxFamily g J c)
include h
theorem two_along {γ : ℝ → M} (hγ : ContMDiff Iᵣ I ∞ γ)
    {U V W : ∀ t, TangentSpace I (γ t)}
    (hu : MaxLine g J (U 0) c)
    (hU : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ U t)
    (hJ : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ (fun s => J (γ s) (U s)) t)
    (hV : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ V t)
    (hW : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ W t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    paperRm g (γ t) (U t) (J (γ t) (U t)) (V t) (W t) =
      paperRm g (γ 0) (U 0) (J (γ 0) (U 0)) (V 0) (W 0) := by
  let f := fun s => paperRm g (γ s) (U s) (J (γ s) (U s)) (V s) (W s)
  have hf (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
    have hd := derivative_paper hγ (hU s hs) (hJ s hs) (hV s hs) (hW s hs)
    rw [h.two_derivative (h.transport hγ hU hu s hs),neg_zero] at hd
    exact hd.hasDerivWithinAt
  refine (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hf s hs).differentiableWithinAt) ?_ ht ⟨le_rfl,zero_le_one⟩
  intro s hs
  rw [(hf s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp

theorem two : TransportedSlots g (twoSlots g J c) (metricRm04 g) := by
  rintro γ hγ _ ⟨u,z,w,hu,rfl⟩
  obtain ⟨U,rfl,hU,hJ⟩ := transport_line_on h.kahler hγ zero_lt_one u
  obtain ⟨Z,rfl,hZ,_⟩ := transport_line_on h.kahler hγ zero_lt_one z
  obtain ⟨W,rfl,hW,_⟩ := transport_line_on h.kahler hγ zero_lt_one w
  let V := ![U,fun t => J (γ t) (U t),Z,W]
  have he (r : ℝ) : (fun i => V i r) = vec4 (I := I) (U r) (J (γ r) (U r)) (Z r) (W r) := by
    funext i; fin_cases i <;> rfl
  refine ⟨V,he 0,?_,?_⟩
  · intro i; fin_cases i <;> first | exact hU | exact hJ | exact hZ | exact hW
  intro t ht
  rw [he]
  refine ⟨⟨_,_,_,h.transport hγ hU hu t ht,rfl⟩,?_⟩
  apply neg_injective
  exact h.two_along hγ hu hU hJ hZ hW t ht

end MaxFamily

end AncientKRF.TwoPlanes
end
