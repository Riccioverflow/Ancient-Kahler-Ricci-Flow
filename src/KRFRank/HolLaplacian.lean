import KRFRank.PairHessian
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

/-! # The rough Laplacian inequality on a maximizing holomorphic plane -/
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

theorem AtSecond.nonneg {f : ℝ → ℝ} {a : ℝ} (h : AtSecond f a) (hm : IsLocalMin f 0) : 0 ≤ a := by
  obtain ⟨d,hf,hd⟩ := h
  have hn : AtSecond (-f) (-a) :=
    ⟨-d,hf.mono (fun _ ht => ht.neg),hd.neg⟩
  exact neg_nonpos.mp (hn.nonpos hm.neg)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hol_geodesic (hk : IsKahler g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (a : TangentSpace I (γ 0)) {c : ℝ} (ha : g.inner (γ 0) a a = 1)
    (hm : bisec (paperRm g (γ 0)) (J (γ 0)) a a = c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c) :
    0 ≤ lineHessian g J (γ 0) a a (mfderiv Iᵣ I γ 0 (1:ℝ)) := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  have hp : transported g J γ U := hU.mono fun t h => ⟨h.1,h.2.1⟩
  have d := line_second hγ hgeo hp hp
  rw [hu] at d
  apply d.nonneg
  change ∀ᶠ t in 𝓝 (0:ℝ), alongLine g J γ U U 0 ≤ alongLine g J γ U U t
  filter_upwards [hU] with t ht
  have he := (hb (γ t) (U t) (ht.2.2.trans ha)).trans_eq hm.symm
  simpa only [alongLine,hu,bisec,paperRm,metricRm04StandardAt_apply,
    metricRm04_apply,neg_le_neg_iff] using he

omit [BoundarylessManifold I M] in
theorem hol_hessian (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    {c : ℝ} (hw : g.inner x u u = 1)
    (hm : bisec (paperRm g x) (J x) u u = c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c)
    (w : TangentSpace I x) : 0 ≤ lineHessian g J x u u w := by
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
  have h1 : g.inner (γ 0) u u = 1 := by
    exact (congrArg (fun p : M => g.inner p u u) h₀).trans hw
  have h2 : bisec (paperRm g (γ 0)) (J (γ 0)) u u = c := by
    exact (congrArg (fun p : M => bisec (paperRm g p) (J p) u u) h₀).trans hm
  have h := hol_geodesic hk (intrinsicGeodesic_contMDiff g hE x w)
    (intrinsicGeodesic_isGeodesic g hE x w) u h1 h2 hb
  let Q (p : M) (z : E) := lineHessian g J p u u z
  exact h.trans_eq (congrArg₂ Q h₀ hv)

omit [BoundarylessManifold I M] in
theorem hol_lap (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    {c : ℝ} (hw : g.inner x u u = 1)
    (hm : bisec (paperRm g x) (J x) u u = c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c) :
    0 ≤ roughLap0SField g (metricRm04 g) x (vec4 u (J x u) u (J x u)) := by
  unfold roughLap0SField covDiv0SField
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g _ (frame g x)]
  exact Finset.sum_nonneg fun _ _ => hol_hessian hk hc hw hm hb _

end AncientKRF.TwoPlanes
end
