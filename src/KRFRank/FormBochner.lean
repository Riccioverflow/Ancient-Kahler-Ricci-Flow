import KRFRank.FormCommutator
import KRFRank.FormHessian
import KRFRank.FormMaximum

/-! # Directional Bochner formula on two complex eigenlines -/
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
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}
  [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem FormClosed.direction (h : FormClosed g J B) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g)
    (hu : ∀ z, B x (vec2 z u) = c * g.inner x u z)
    (hv : ∀ z, B x (vec2 v z) = d * g.inner x v z)
    (hv' : ∀ z, B x (vec2 (J x v) z) = d * g.inner x (J x v) z) :
    let D := metricNabla0S g (metricNabla0S g B) x
    D (vec4 u u v v) = D (vec4 v u v u) + D (vec4 (J x v) u (J x v) u) +
      (d-c) * bisec (paperRm g x) (J x) u v := by
  dsimp only
  rw [(h.hessian hk hc x u v).1,(hk.identities x).b_sectional]
  linarith only [form_commutator hk hu hv,form_commutator hk hu hv']

omit [BoundarylessManifold I M] in
theorem FormClosed.bochner (h : FormClosed g J B) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g)
    (hu : ∀ z, B x (vec2 z u) = c * g.inner x u z)
    (hu' : ∀ z, B x (vec2 z (J x u)) = c * g.inner x (J x u) z)
    (hv : ∀ z, B x (vec2 v z) = d * g.inner x v z)
    (hv' : ∀ z, B x (vec2 (J x v) z) = d * g.inner x (J x v) z) :
    let D := metricNabla0S g (metricNabla0S g B) x
    D (vec4 u u v v) + D (vec4 (J x u) (J x u) v v) =
      D (vec4 v v u u) + D (vec4 (J x v) (J x v) u u) +
      2 * (d-c) * bisec (paperRm g x) (J x) v u := by
  dsimp only
  rw [h.direction hk hc hu hv hv',h.direction hk hc hu' hv hv',
    (hk.identities x).b_J,(hk.identities x).b_symm u v,
    (h.hessian hk hc x v u).2,(h.hessian hk hc x (J x v) u).2]
  ring

end AncientKRF.TwoPlanes
end
