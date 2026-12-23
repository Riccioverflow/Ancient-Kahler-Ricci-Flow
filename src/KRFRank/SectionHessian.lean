import KRFRank.SectionSecond

/-! # Spatial comparison with a smooth barrier using the connection Hessian -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


open DifferentialGeometry.Geometry.Geodesic.Equation

omit [BoundarylessManifold I M] in
theorem value_geodesic (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    {f : M → ℝ} (hf : ContMDiff I Iᵣ ∞ f)
    (a b : TangentSpace I (γ 0)) {c : ℝ} (hw : weight g (γ 0) a b = 1)
    (hm : testValue g J (γ 0) a b = c - f (γ 0))
    (hb : ∀ᶠ y in 𝓝 (γ 0), ∀ z w, testValue g J y z w ≤ (c-f y) * weight g y z w ^ 2) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    lineHessian g J (γ 0) a a w + lineHessian g J (γ 0) b b w -
      2 * lineHessian g J (γ 0) a b w + hessFun g f (γ 0) w w ≤ 0 := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  obtain ⟨V,hv,hV⟩ := line_transport hk hγ b
  have hp : transported g J γ U := hU.mono fun t h => ⟨h.1,h.2.1⟩
  have hq : transported g J γ V := hV.mono fun t h => ⟨h.1,h.2.1⟩
  have d := ((line_second hγ hgeo hp hp).combine (line_second hγ hgeo hq hq)
    (line_second hγ hgeo hp hq)).add (function_second hγ hgeo hf)
  have h₁ := stationary_inner (g := g) hγ (U := U) (V := V)
    (hU.mono fun _ h => h.1) (hV.mono fun _ h => h.1)
  have h₂ := stationary_inner (g := g) hγ (U := U) (V := fun s => J (γ s) (V s))
    (hU.mono fun _ h => h.1) (hV.mono fun _ h => h.2.1)
  rw [hu,hv] at d
  apply d.nonpos
  change ∀ᶠ t in 𝓝 (0:ℝ), onPair J (γ t) (U t) (V t) (metricRm04 g (γ t)) + f (γ t) ≤
    onPair J (γ 0) (U 0) (V 0) (metricRm04 g (γ 0)) + f (γ 0)
  filter_upwards [hU,hV,h₁,h₂,hγ.continuous.continuousAt.eventually hb]
    with t ht ht' hi hj hbt
  have hv' := hbt (U t) (V t)
  have hw' : weight g (γ t) (U t) (V t) = 1 := by
    unfold weight at hw ⊢
    rw [ht.2.2,ht'.2.2,hw]
  unfold testValue overlap at hv' hm
  rw [hw',hi,hj,hu,hv] at hv'
  rw [hw] at hm
  rw [hu,hv]
  linarith only [hv',hm]

end AncientKRF.TwoPlanes
end
