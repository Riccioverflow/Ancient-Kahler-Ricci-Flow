import KRFRank.StrictShrinker

/-! # Every extreme Ricci direction lies over a critical point of the potential -/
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


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction


variable {f : C^∞⟮I,M;ℝ⟯} {σ : ℝ} {U : ∀ t, TangentSpace I (γ t)}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]


variable [CompactSpace M]

theorem soliton_extreme_critical (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f σ) (hb : StrictBK g J) (hu : g.inner x u u = 1)
    (he : (∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g x u u ≤ ricciTensor g y v v) ∨
      (∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g y v v ≤ ricciTensor g x u u)) :
    gradientFun g f x = 0 := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨γ,hγ,h₀,hv⟩ := curve_with_velocity g x (gradientFun g f x)
  subst x
  obtain ⟨U,hU,hU'⟩ := line_transport hk hγ u
  subst u
  have hd := gradient_ricci_derivative hk hc hs hγ (t := 0) hv hU'.self_of_nhds.1
  let a (t : ℝ) := ricciTensor g (γ t) (U t) (U t)
  have hm : IsLocalMin a 0 ∨ IsLocalMax a 0 := by
    rcases he with hi | hi
    · left
      filter_upwards [hU'] with t ht
      exact hi _ _ (ht.2.2.trans hu)
    right
    filter_upwards [hU'] with t ht
    exact hi _ _ (ht.2.2.trans hu)
  have hn : U 0 ≠ 0 := by
    intro h
    rw [h,map_zero] at hu
    exact zero_ne_one hu
  by_contra hp
  have hl := (hb _ _ _ hn hp).ne'
  rcases hm with hm|hm <;> exact hl (hm.hasDerivAt_eq_zero hd)


end AncientKRF.TwoPlanes
end
