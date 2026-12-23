import KRFRank.PairTouchAlong
import KRFRank.SectionLaplacian

/-! # Trace of the test Hessian with a prescribed basis direction -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

variable {f : C^∞⟮I,M;ℝ⟯}

open DifferentialGeometry.Analysis.Calculus
variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem PairTouch.hessian (h : PairTouch g J B f u v ε K b)
    (hk : IsKahler g J) (hc : RiemannianMetricComplete g) (w : TangentSpace I x) :
    ε*slope K (b+f x) (formAt B x u v) * (
      metricNabla0S g (metricNabla0S g B) x (metricTraceInput (I := I) w w (vec2 u v)) -
        hessFun g f x w w +
        K * (metricNabla0S g B x (vec3 w u v) - mvfderiv (I := I) (f : M → ℝ) x w)^2) ≤
      -lineHessian g J x u v w := by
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
  have ht : PairTouch g J B f (x := γ 0) u v ε K b :=
    (congrArg (fun p : M => PairTouch g J B f (x := p) u v ε K b) h₀).mpr h
  have he := ht.along (intrinsicGeodesic_contMDiff g hE x w)
    (intrinsicGeodesic_isGeodesic g hE x w) hk
  let P (y : M) (z : E) := ε*slope K (b+f y) (formAt B y u v) * (
    metricNabla0S g (metricNabla0S g B) y (metricTraceInput (I := I) z z (vec2 u v)) -
      hessFun g f y z z +
      K * (metricNabla0S g B y (vec3 z u v) - mvfderiv (I := I) (f : M → ℝ) y z)^2)
  let Q (y : M) (z : E) := -lineHessian g J y u v z
  exact (congrArg₂ P h₀ hv).symm.trans_le (he.trans_eq (congrArg₂ Q h₀ hv))

omit [BoundarylessManifold I M] in
theorem PairTouch.trace (h : PairTouch g J B f u v ε K b)
    (hk : IsKahler g J) (hc : RiemannianMetricComplete g) {w : TangentSpace I x}
    (hw : g.inner x w w = 1) :
    ε*slope K (b+f x) (formAt B x u v) * (
      roughLap0SField g B x (vec2 u v) - laplacian (leviCivitaConnection g) g f x +
        K * (metricNabla0S g B x (vec3 w u v) - mvfderiv (I := I) (f : M → ℝ) x w)^2) ≤
    -roughLap0SField g (metricRm04 g) x (vec4 u (J x u) v (J x v)) := by
  obtain ⟨e,i,he,hi⟩ := through_unit hw
  unfold roughLap0SField covDiv0SField
  rw [laplacian_eq_sum_hessFun g f f.contMDiff x _ he,
    metricTraceFirstTwoField_apply_orthonormal_basis g _ he,
    metricTraceFirstTwoField_apply_orthonormal_basis g _ he]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.hessian hk hc (e j))
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at hl
  refine le_trans ?_ hl
  apply mul_le_mul_of_nonneg_left _ (mul_pos h.pos (mul_pos h.strict (Real.exp_pos _))).le
  apply add_le_add le_rfl
  rw [← hi]
  exact Finset.single_le_sum (fun j _ => mul_nonneg h.strict.le (sq_nonneg _)) (Finset.mem_univ i)


end AncientKRF.TwoPlanes
end
