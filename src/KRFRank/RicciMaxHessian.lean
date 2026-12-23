import KRFRank.RicciHessian

/-! # Second derivative test for the largest eigenvalue of Ricci -/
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

open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation
omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem stationary_second_two (A : Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hgeo : IsGeodesic (I := I) g γ)
    (V : Fin 2 → ∀ t, TangentSpace I (γ t)) (hV : ∀ᶠ s in 𝓝 (0:ℝ), ∀ i, Stationary g γ (V i) s) :
    let v := mfderiv Iᵣ I γ 0 (1:ℝ)
    AtSecond (fun s => A (γ s) (fun i => V i s))
      (metricNabla0S g (metricNabla0S g A) (γ 0)
        (metricTraceInput (I := I) v v (fun i => V i 0))) := by
  let D := fun s : ℝ => mfderiv Iᵣ I γ s (1:ℝ)
  have hd : Stationary g γ D 0 := by
    have hv : Coordinates.IsSmoothVariation (I := I) (fun _ => γ) :=
      ((hγ.of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ ∞)).comp contMDiff_snd)
    exact ⟨FirstVariation.velocityField_chartRep_differentiableAt (I := I) (fun _ => γ) hv 0,
      covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ 0
        (hγ.contMDiffAt.of_le (by decide)) (hgeo 0)⟩
  let W : Fin 3 → ∀ t, TangentSpace I (γ t) := Fin.cons D V
  have hw (i) : Stationary g γ (W i) 0 := by
    cases i using Fin.cases with
    | zero => exact hd
    | succ j => exact hV.self_of_nhds j
  have he (s : ℝ) : (fun i => W i s) = Fin.cons (D s) (fun i => V i s) := by
    funext i
    cases i using Fin.cases <;> rfl
  have hh : metricTraceInput (I := I) (D 0) (D 0) (fun i => V i 0) =
      Fin.cons (D 0) (fun i => W i 0) := by
    funext i
    fin_cases i <;> rfl
  dsimp only
  refine ⟨fun s => metricNabla0S g A (γ s) (fun i => W i s),?_,?_⟩
  · filter_upwards [hV] with s hs
    rw [he]
    exact stationary_derivative A hγ V hs
  change HasDerivAt _ (metricNabla0S g (metricNabla0S g A) (γ 0)
    (metricTraceInput (I := I) (D 0) (D 0) (fun i => V i 0))) 0
  rw [hh]
  exact stationary_derivative (metricNabla0S g A) hγ W hw

variable {c : ℝ}
theorem ricci_max_along (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ)
    (hgeo : IsGeodesic (I := I) g γ) (a : TangentSpace I (γ 0))
    (ha : g.inner (γ 0) a a = 1) (hm : ricciTensor g (γ 0) a a = c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → ricciTensor g y z z ≤ c) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    metricNabla2Ric g (γ 0) (vec4 w w a a) ≤ 0 := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  let V : Fin 2 → ∀ t, TangentSpace I (γ t) := fun _ => U
  have hV : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Stationary g γ (V i) t :=
    hU.mono (fun _ ht _ => ht.1)
  have d := stationary_second_two (metricRicci g) hγ hgeo V hV
  let w := mfderiv Iᵣ I γ 0 (1:ℝ)
  have hv (t) : (fun i => V i t) = vec2 (I := I) (U t) (U t) := by
    funext i; fin_cases i <;> rfl
  have hv' : metricTraceInput (I := I) w w (vec2 a a) = vec4 (I := I) w w a a := by
    funext i; fin_cases i <;> rfl
  simp only [hv,hu,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at d
  rw [hv'] at d
  apply d.nonpos
  filter_upwards [hU] with t ht
  rw [hu,hm]
  exact hb _ _ (ht.2.2.trans ha)

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
theorem ricci_max_hessian (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hu : g.inner x u u = 1) (hm : ricciTensor g x u u = c)
    (hb : ∀ y : M, ∀ z, g.inner y z z = 1 → ricciTensor g y z z ≤ c)
    (w : TangentSpace I x) : metricNabla2Ric g x (vec4 w w u u) ≤ 0 := by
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
    exact (congrArg (fun p : M => g.inner p u u) h₀).trans hu
  have h2 : ricciTensor g (γ 0) u u = c := by
    exact (congrArg (fun p : M => ricciTensor g p u u) h₀).trans hm
  have h := ricci_max_along hk (intrinsicGeodesic_contMDiff g hE x w)
    (intrinsicGeodesic_isGeodesic g hE x w) u h1 h2 hb
  let Q (p : M) (z : E) := metricNabla2Ric g p (vec4 z z u u)
  exact (congrArg₂ Q h₀ hv).symm.trans_le h

end AncientKRF.TwoPlanes
end
