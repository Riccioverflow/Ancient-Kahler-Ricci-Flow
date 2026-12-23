import KRFRank.HolUpperRigid
import KRFRank.HolLaplacian
import KRFRank.MaxLine

/-! # Lower bounds at a global maximum on a positive Kähler–Einstein manifold -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

theorem Einstein.hol_lower (he : Einstein g l) (hk : IsKahler g J)
    (hu : g.inner x u u = 1)
    (hm : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c) :
    4*l ≤ c*((Rk:ℝ)+2) := by
  by_contra! ht
  have hc := he.hol_upper_rigid hk ht.le hm
  obtain ⟨f,_,hf,_⟩ := through_unit hu
  have hs (i : Fin Rk) : bisec (paperRm g x) (J x) u (f i) =
      bisec (complexSpaceTensor g J c x) (J x) u (f i) := hc.curvature hk x u (J x u) (f i) _
  have hb := bisectional_trace hk hf u
  simp only [hs,space_trace hk c hf,he x,hu,mul_one] at hb
  linarith only [hb,ht]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem Einstein.max_conditions (he : Einstein g l) (hl : 0 < l)
    (hc : RiemannianMetricComplete g) (h : MaxLine g J u c)
    (hm : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c) :
    0 < c ∧ c * ricciTensor g x u u ≤
      curvatureQuadraticCombination g (metricRm04 g) x (vec4 u (J x u) u (J x u)) := by
  have hk := h.kahler
  have hu := h.unit
  have hp := hol_lap hk hc hu h.value hm
  have hs := he.static hl x (vec4 u (J x u) u (J x u))
  have hr : metricRm04 g x (vec4 u (J x u) u (J x u)) = -c := by
    rw [← h.value]
    simp only [bisec,paperRm,metricRm04StandardAt_apply,neg_neg,metricRm04_apply]
  rw [hol_drift hk hu h.value (hm x),he x,hu,mul_one,hr] at hs
  refine ⟨?_,?_⟩
  · have hp' : 0 < c*((Rk:ℝ)+2) := lt_of_lt_of_le (by positivity) (he.hol_lower hk hu hm)
    exact pos_of_mul_pos_left hp' (by positivity)
  rw [he x,hu,mul_one]
  linarith only [hs,hp]


end AncientKRF.TwoPlanes
end
