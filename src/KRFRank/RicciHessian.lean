import KRFRank.RicciClosed
import DifferentialGeometry.Geometry.Curvature.Bochner.ContractedBianchi

/-! # Differentiating the closed Ricci form, with parallel test fields -/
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


omit [BoundarylessManifold I M] in
theorem dRic_along (hγ : ContMDiff Iᵣ I ∞ γ)
    {A B Z : ∀ t, TangentSpace I (γ t)} (ha : Stationary g γ A 0)
    (hb : Stationary g γ B 0) (hz : Stationary g γ Z 0) :
    HasDerivAt (fun t => dRic g (γ t) (A t) (B t) (Z t))
      (metricNabla2Ric g (γ 0) (vec4 (mfderiv Iᵣ I γ 0 (1:ℝ)) (A 0) (B 0) (Z 0))) 0 := by
  let V : Fin 3 → ∀ t, TangentSpace I (γ t) := ![A,B,Z]
  have hp (i : Fin 3) : Stationary g γ (V i) 0 := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hz
  have he (t : ℝ) : (fun i => V i t) = vec3 (I := I) (A t) (B t) (Z t) := by
    funext i; fin_cases i <;> rfl
  have hd := stationary_derivative (metricNabla0S g (metricRicci g)) hγ V hp
  have hv : Fin.cons (mfderiv Iᵣ I γ 0 (1:ℝ)) (vec3 (I := I) (A 0) (B 0) (Z 0)) =
      vec4 (I := I) (mfderiv Iᵣ I γ 0 (1:ℝ)) (A 0) (B 0) (Z 0) := by
    funext i; fin_cases i <;> rfl
  simp only [he,hv] at hd
  exact hd

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem ricci_hessian_along (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hγ : ContMDiff Iᵣ I ∞ γ) (a z : TangentSpace I (γ 0)) :
    let y := γ 0
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    metricNabla2Ric g y (vec4 w a z z) =
      metricNabla2Ric g y (vec4 w z z a) + metricNabla2Ric g y (vec4 w (J y z) (J y z) a) := by
  obtain ⟨A,ha,hA⟩ := line_transport hk hγ a
  obtain ⟨Z,hz,hZ⟩ := line_transport hk hγ z
  obtain ⟨hz₀,hz₁,_⟩ := hZ.self_of_nhds
  have ha₀ := hA.self_of_nhds.1
  have h₁ := dRic_along hγ ha₀ hz₀ hz₀
  have h₂ := (dRic_along hγ hz₀ hz₀ ha₀).add (dRic_along hγ hz₁ hz₁ ha₀)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall
    (fun t => dRic_closed hk hc (γ t) (A t) (Z t))))
  rw [ha,hz] at he
  exact he

omit [BoundarylessManifold I M] in
theorem ricci_hessian (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (x : M) (w z : TangentSpace I x) :
    metricNabla2Ric g x (vec4 w w z z) =
      metricNabla2Ric g x (vec4 w z z w) + metricNabla2Ric g x (vec4 w (J x z) (J x z) w) := by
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
  have h := ricci_hessian_along hk hc (intrinsicGeodesic_contMDiff g hE x w) w z
  let Q (y : M) (v : E) := metricNabla2Ric g y (vec4 v w z z)
  let R (y : M) (v : E) := metricNabla2Ric g y (vec4 v z z w) +
    metricNabla2Ric g y (vec4 v (J y z) (J y z) w)
  exact (congrArg₂ Q h₀ hv).symm.trans (h.trans (congrArg₂ R h₀ hv))

end AncientKRF.TwoPlanes
end
