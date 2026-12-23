import FullKRF.ObcGeodesic
import KRFRank.NullHessian

/-! # Trace of the spatial inequality for the two-line test -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


variable [I.Boundaryless] [T2Space M]
open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {f : M → ℝ}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
variable [CompleteSpace E]
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]



theorem hess_bound (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hf : Regular g x f) (hm : test g J (f x) δ u v = 0)
    (hb : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace I y, 0 ≤ test g J (f y) δ a b)
    (w : TangentSpace I x) :
    lineHessian g J x u v w ≤
      g.inner x (leviCivitaConnection g (gradientFun g f) x w) w * overlap g J u v := by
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
  have hf' : Regular g (γ 0) f := h₀.symm ▸ hf
  have hb' : ∀ᶠ y in 𝓝 (γ 0), ∀ a b : TangentSpace I y, 0 ≤ test g J (f y) δ a b := by
    rw [h₀]
    exact hb
  have hm' : test g J (f (γ 0)) δ (x := γ 0) u v = 0 :=
    (congrArg (fun p : M => test g J (f p) δ (x := p) u v) h₀).trans hm
  have h := compare_along hk (intrinsicGeodesic_contMDiff g hE x w)
    (intrinsicGeodesic_isGeodesic g hE x w) u v hf' hm' hb'
  let Q (p : M) (z : E) := lineHessian g J p u v z
  let P (p : M) (z : E) :=
    g.inner p (leviCivitaConnection g (gradientFun g f) p z) z * overlap g J (x := p) u v
  exact ((congrArg₂ Q h₀ hv).symm.trans_le h).trans_eq (congrArg₂ P h₀ hv)

theorem lap_bound (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hf : Regular g x f) (hm : test g J (f x) δ u v = 0)
    (hb : ∀ᶠ y in 𝓝 x, ∀ a b : TangentSpace I y, 0 ≤ test g J (f y) δ a b) :
    roughLap0SField g (metricRm04 g) x (vec4 u (J x u) v (J x v)) ≤
      laplacian (leviCivitaConnection g) g f x * overlap g J u v := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis g x
  have ht := linearMap_trace_eq_sum_inv_inner_apply g x e _
    (metricInverseInBasis_identity_of_orthonormal g e he)
    (leviCivitaConnection g (gradientFun g f) x).toLinearMap
  simp [identityInvMetric,diagonalInvMetric] at ht
  unfold roughLap0SField covDiv0SField laplacian divergence
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g e he,ht,Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => hess_bound hk hc hf hm hb _

end AncientKRF.Paper.Orthogonal
end
