import KRFRank.HolLaplacian

/-! # The second variation of a vanishing bisectional curvature -/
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

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]


open DifferentialGeometry.Geometry.Geodesic.Equation


omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem null_geodesic (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (a b : TangentSpace I (γ 0))
    (hm : bisec (paperRm g (γ 0)) (J (γ 0)) a b = 0)
    (hb : ∀ y, NonnegBK (paperRm g y) (J y)) :
    lineHessian g J (γ 0) a b (mfderiv Iᵣ I γ 0 (1:ℝ)) ≤ 0 := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  obtain ⟨V,hv,hV⟩ := line_transport hk hγ b
  have hp : transported g J γ U := hU.mono fun t h => ⟨h.1,h.2.1⟩
  have hq : transported g J γ V := hV.mono fun t h => ⟨h.1,h.2.1⟩
  have d := line_second hγ hgeo hp hq
  rw [hu,hv] at d
  apply d.nonpos
  change ∀ᶠ t in 𝓝 (0:ℝ), alongLine g J γ U V t ≤ alongLine g J γ U V 0
  filter_upwards with t
  have he := hm.le.trans (hb (γ t) (U t) (V t))
  simpa only [alongLine,hu,hv,bisec,paperRm,metricRm04StandardAt_apply,
    metricRm04_apply,neg_le_neg_iff] using he

omit [BoundarylessManifold I M] in
theorem null_hessian (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hm : bisec (paperRm g x) (J x) u v = 0)
    (hb : ∀ y, NonnegBK (paperRm g y) (J y)) (w : TangentSpace I x) :
    lineHessian g J x u v w ≤ 0 := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := I) g := fun z r =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z r
  let γ := intrinsicGeodesic g hE x w
  have h₀ : γ 0 = x := intrinsicGeodesic_zero g hE x w
  have hv : (mfderiv Iᵣ I γ 0 (1:ℝ) : E) = w := intrinsicGeodesic_mfderiv_zero g hE x w
  have h₁ : bisec (paperRm g (γ 0)) (J (γ 0)) u v = 0 :=
    (congrArg (fun p : M => bisec (paperRm g p) (J p) u v) h₀).trans hm
  have h := null_geodesic hk (intrinsicGeodesic_contMDiff g hE x w)
    (intrinsicGeodesic_isGeodesic g hE x w) u v h₁ hb
  let Q (p : M) (z : E) := lineHessian g J p u v z
  exact (congrArg₂ Q h₀ hv).symm.trans_le h

omit [BoundarylessManifold I M] in
theorem null_lap (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hm : bisec (paperRm g x) (J x) u v = 0)
    (hb : ∀ y, NonnegBK (paperRm g y) (J y)) :
    roughLap0SField g (metricRm04 g) x (vec4 u (J x u) v (J x v)) ≤ 0 := by
  unfold roughLap0SField covDiv0SField
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g _ (frame g x)]
  exact Finset.sum_nonpos fun _ _ => null_hessian hk hc hm hb _

end AncientKRF.TwoPlanes
end
