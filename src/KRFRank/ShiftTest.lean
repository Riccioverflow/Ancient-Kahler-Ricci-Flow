import KRFRank.ContactHessian
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve

/-! # Horizontal differentials after a scalar change of a tensor test -/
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
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {C b t r ε K : ℝ}

open DifferentialGeometry.Analysis.Calculus
open MetricCompatibility.Tensor
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯

def shiftTest (g : SmoothRiemannianMetric I M) (B : B₂) (f : Fn) : B₂ :=
  B - tensor0SFieldSmulByFun ∞ f f.contMDiff (metricTensorField g)

omit [I.Boundaryless] [CompleteSpace E] [BoundarylessManifold I M] [T2Space M] in
theorem shift_value (B : B₂) (f : Fn) (hu : g.inner x u u = 1) :
    formAt (shiftTest g B f) x u u = formAt B x u u - f x := by
  change B x (vec2 u u) - (f x • metricTensorField g x) (vec2 u u) = _
  rw [TensorField.Tensor0SSpace.smul_apply,smul_eq_mul,formAt_apply]
  change _ - f x * g.inner x u u = _
  rw [hu,mul_one]

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem shift_along (hk : IsKahler g J) (B : B₂) (f : Fn) (hγ : ContMDiff Iᵣ I ∞ γ)
    {a : TangentSpace I (γ 0)} (ha : g.inner (γ 0) a a = 1) :
    let w := mfderiv Iᵣ I γ 0 (1:ℝ)
    metricNabla0S g (shiftTest g B f) (γ 0) (vec3 w a a) =
       metricNabla0S g B (γ 0) (vec3 w a a) - mvfderiv (I := I) (f : M → ℝ) (γ 0) w := by
  obtain ⟨U,hu,hU⟩ := line_transport hk hγ a
  let V : Fin 2 → ∀ t, TangentSpace I (γ t) := fun _ => U
  let w := mfderiv Iᵣ I γ 0 (1:ℝ)
  have hd (A : B₂) : HasDerivAt (fun t => formAt A (γ t) (U t) (U t))
      (metricNabla0S g A (γ 0) (vec3 w a a)) 0 := by
    have he := stationary_derivative A hγ V (t := 0) (fun _ => hU.self_of_nhds.1)
    have hv (s) : (fun i => V i s) = vec2 (I := I) (U s) (U s) := by
      funext i; fin_cases i <;> rfl
    have hs : Fin.cons w (vec2 (I := I) a a) = vec3 (I := I) w a a := by
      funext i; fin_cases i <;> rfl
    simp only [hv,hu] at he
    rw [hs] at he
    exact he
  have df := hasDerivAt_comp_mfderiv_along I f γ 0
    (f.contMDiff.mdifferentiable (by simp) _) (hγ.mdifferentiable (by simp) _)
  refine (hd (shiftTest g B f)).unique (((hd B).sub df).congr_of_eventuallyEq ?_)
  filter_upwards [hU] with s hs
  exact shift_value B f (hs.2.2.trans ha)

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem shift_derivative (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (B : B₂) (f : Fn) (hu : g.inner x u u = 1) (w : TangentSpace I x) :
    metricNabla0S g (shiftTest g B f) x (vec3 w u u) =
       metricNabla0S g B x (vec3 w u u) - mvfderiv (I := I) (f : M → ℝ) x w := by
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
  have h := shift_along hk B f (intrinsicGeodesic_contMDiff g hE x w) h1
  let P (y : M) (z : E) := metricNabla0S g (shiftTest g B f) y (vec3 z u u)
  let Q (y : M) (z : E) := metricNabla0S g B y (vec3 z u u) - mvfderiv (I := I) (f : M → ℝ) y z
  exact (congrArg₂ P h₀ hv).symm.trans (h.trans (congrArg₂ Q h₀ hv))


end AncientKRF.TwoPlanes
end
