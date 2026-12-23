import KRFRank.WeightHessian
import KRFRank.FormMaximum

/-! # Signs of all weights above the extreme Ricci values -/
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

open Soliton
variable [CompactSpace M]

theorem max_ricci_weights (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : StrictBK g J) (hu : g.inner x u u = 1)
    (he : ∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g y v v ≤ ricciTensor g x u u)
    (hv : v ≠ 0) (hw : Weight g x v c) : c ≤ 0 := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  have hp := soliton_extreme_critical hk hs hb hu (Or.inr he)
  have ha := form_max_hessian hk hc (B := metricRicci g) hu rfl
    (fun y z hz => by simpa only [metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] using he y z hz) v
  have hn : u ≠ 0 := by
    intro h
    rw [h,map_zero] at hu
    exact zero_ne_one hu
  rw [weight_hessian hk hc hs hp hw] at ha
  by_contra! h
  exact (not_lt.mpr ha) (mul_pos h (hb _ _ _ hn hv))

theorem min_ricci_weights (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : StrictBK g J) (hu : g.inner x u u = 1)
    (he : ∀ y : M, ∀ v, g.inner y v v = 1 → ricciTensor g x u u ≤ ricciTensor g y v v)
    (hv : v ≠ 0) (hw : Weight g x v c) : 0 ≤ c := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  have hp := soliton_extreme_critical hk hs hb hu (Or.inl he)
  have ha := form_min_hessian hk hc (B := metricRicci g) hu rfl
    (fun y z hz => by simpa only [metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] using he y z hz) v
  have hn : u ≠ 0 := by
    intro h
    rw [h,map_zero] at hu
    exact zero_ne_one hu
  rw [weight_hessian hk hc hs hp hw] at ha
  by_contra! h
  exact (not_lt.mpr ha) (mul_neg_of_neg_of_pos h (hb _ _ _ hn hv))


end AncientKRF.TwoPlanes
end
