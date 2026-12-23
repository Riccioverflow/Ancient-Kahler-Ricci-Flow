import KRFRank.FormGap

/-! # Vanishing of the primitive representative under positive orthogonal bisectional curvature -/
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


variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem FormClosed.vanish [CompactSpace M] [Nonempty M] (h : FormClosed g J B)
    (hk : IsKahler g J) (hc : RiemannianMetricComplete g) (hd : Module.finrank ℝ E = 4)
    (hs : ∀ (y : M) (a b : TangentSpace I y), B y (vec2 a b) = B y (vec2 b a))
    (hj : ∀ (y : M) (z : TangentSpace I y), B y (vec2 (J y z) (J y z)) = B y (vec2 z z))
    (ht : ∀ y, metricTracePair0SAt g (B y) = 0)
    (hp : ∀ y : M, ∀ a b, Adapted g J y ![a,J y a,b,J y b] →
      0 < bisec (paperRm g y) (J y) a b) :
    ∀ y, B y = 0 := by
  obtain ⟨p,a,ha,hm⟩ := form_max B hk hd
  let m := B p (vec2 a a)
  have hb : ∀ (y : M) (z : TangentSpace I y), g.inner y z z = 1 → B y (vec2 z z) ≤ m := hm
  have hl : ∀ (y : M) (z : TangentSpace I y), g.inner y z z = 1 → -m ≤ B y (vec2 z z) :=
    fun y _ hz => form_lower hk hd (hj y) (ht y) (hb y) hz
  obtain ⟨b,he⟩ := extend_unit hk hd ha
  have hb' : g.inner p b b = 1 := by simpa using he.orth 2 2
  have heq : metricTracePair0SAt g (B p) = 2 * (m + B p (vec2 b b)) := he.form_trace hd (hj p)
  have hmin : B p (vec2 b b) = -m := by linarith only [heq,ht p]
  have hg := h.gap hk hc (hs p) (hj p) hb' ha hmin rfl hl hb
  have hn := nonpos_of_mul_nonpos_left hg (hp p a b he)
  intro y
  refine form_zero_of_unit (g := g) (hs y) (fun z hz => ?_)
  linarith only [hl y z hz,hb y z hz,hn]

end AncientKRF.TwoPlanes
end
