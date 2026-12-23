import FullKRF.PicGeodesic
import FullKRF.ObcLaplacian

/-! # Hessian and traced comparison at a null test -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Iₙ" => (𝓡 n)
variable {γ : ℝ → M} {f : M → ℝ}
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]



theorem hess_bound (hc : RiemannianMetricComplete G)
    (hf : Regular G x f) (hz : bil G u u = 0) (hm : test G (f x) δ u v = 0)
    (hb : ∀ᶠ y in 𝓝 x, Good G y (f y) δ)
    (w : TangentSpace Iₙ x) :
    combine (hess4 G x w) u v ≤
      G.inner x (leviCivitaConnection G (gradientFun G f) x w) w * ‖bil G u v‖^2 := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace Iₙ x) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace Iₙ x) :=
    ⟨⟨G.inner,G.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric Iₙ M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric Iₙ M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := Iₙ) G := fun z r =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm G z r
  let γ := intrinsicGeodesic G hE x w
  have h₀ : γ 0 = x := intrinsicGeodesic_zero G hE x w
  have hv : (mfderiv Iᵣ Iₙ γ 0 (1:ℝ) : (EuclideanSpace ℝ (Fin n))) = w := intrinsicGeodesic_mfderiv_zero G hE x w
  have hf' : Regular G (γ 0) f := h₀.symm ▸ hf
  have hb' : ∀ᶠ y in 𝓝 (γ 0), Good G y (f y) δ := by
    rw [h₀]
    exact hb
  have hm' : test G (f (γ 0)) δ (x := γ 0) u v = 0 :=
    (congrArg (fun p : M => test G (f p) δ (x := p) u v) h₀).trans hm
  have hz' : bil G (x := γ 0) u u = 0 :=
    (congrArg (fun p : M => bil G (x := p) u u) h₀).trans hz
  have h := compare_along (intrinsicGeodesic_contMDiff G hE x w)
    (intrinsicGeodesic_isGeodesic G hE x w) u v hf' hz' hm' hb'
  let Q (p : M) (z : (EuclideanSpace ℝ (Fin n))) := combine (hess4 G p z) u v
  let P (p : M) (z : (EuclideanSpace ℝ (Fin n))) :=
    G.inner p (leviCivitaConnection G (gradientFun G f) p z) z * ‖bil G (x := p) u v‖^2
  exact ((congrArg₂ Q h₀ hv).symm.trans_le h).trans_eq (congrArg₂ P h₀ hv)

theorem lap_bound (hc : RiemannianMetricComplete G)
    (hf : Regular G x f) (hz : bil G u u = 0) (hm : test G (f x) δ u v = 0)
    (hb : ∀ᶠ y in 𝓝 x, Good G y (f y) δ) :
    value (roughLap0SField G (metricRm04 G) x) u v ≤
      laplacian (leviCivitaConnection G) G f x * ‖bil G u v‖^2 := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  have ht := linearMap_trace_eq_sum_inv_inner_apply G x e _
    (metricInverseInBasis_identity_of_orthonormal G e he)
    (leviCivitaConnection G (gradientFun G f) x).toLinearMap
  simp [identityInvMetric,diagonalInvMetric] at ht
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hess_bound hc hf hz hm hb (e i)
  rw [value_real]
  unfold roughLap0SField covDiv0SField laplacian divergence
  rw [ht,Finset.sum_mul]
  simp only [combine,metricTraceFirstTwoField_apply_orthonormal_basis G e he,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact hu

end Isotropic

end Paper
end AncientKRF
end
