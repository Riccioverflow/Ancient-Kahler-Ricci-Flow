import FullKRF.PicAlong

/-! # Maximum principle at a supported linear curvature functional -/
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
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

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
variable {γ : ℝ → M} {f : M → ℝ}
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]




variable {a c : ℝ} {D : ℝ → ℝ → ℂ → Prop}

theorem hess_bound (hc : RiemannianMetricComplete G)
    (hf : Regular G x (metricScalarAt G)) (hs : supports D G a b c)
    (hu : accepts D G u v) (hm : upper G a b c u v = 0)
    (w : Tx) : hess G a b c u v w ≤ 0 := by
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

  have hf' : Regular G (γ 0) (metricScalarAt G) := h₀.symm ▸ hf
  have hu' : accepts D G (x := γ 0) u v := by rw [h₀]; exact hu
  have hm' : upper G a b c (x := γ 0) u v = 0 :=
    (congrArg (fun p : M => upper G a b c (x := p) u v) h₀).trans hm
  have hh := along (intrinsicGeodesic_contMDiff G hE x w)
    (intrinsicGeodesic_isGeodesic G hE x w) u v hf' hs hu' hm'
  let Q (p : M) (z : EuclideanSpace ℝ (Fin n)) := hess G a b c (x := p) u v z
  exact (congrArg₂ Q h₀ hv).symm.trans_le hh

theorem spatial_bound (ht : t < 0) (hs : supports D (gₜ) a b c)
    (hu : accepts D (gₜ) u v) (hm : upper (gₜ) a b c u v = 0) :
    spatial F.S t a b c u v ≤ 0 := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis (gₜ) x
  have hh := linearMap_trace_eq_sum_inv_inner_apply (gₜ) x e _
    (metricInverseInBasis_identity_of_orthonormal (gₜ) e he)
    (leviCivitaConnection (gₜ) (gradientFun (gₜ) (F.S.scalar t)) x).toLinearMap
  simp [identityInvMetric,diagonalInvMetric] at hh
  have hb := hess_bound (F.complete t ht.le) (scalar_regular F ht x) hs hu hm
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun i _ => hb (e i)
  simp only [hess,hessRho,combine,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sum_ric he] at hsum
  rw [spatial,value_real]
  unfold roughLap0SField covDiv0SField laplacian divergence
  rw [hh]
  simp only [combine,metricTraceFirstTwoField_apply_orthonormal_basis _ e he]
  exact hsum

theorem maximum (ht : t < 0) (hr : RealPropagation.RicNonneg (gₜ) x)
    (hu : accepts D (gₜ) u v) (hm : upper (gₜ) a b c u v = 0)
    (h : ∀ s ≤ t, supports D (F.S.metric s) a b c) : 0 ≤ source (gₜ) a b c u v := by
  have htime := time (F := F) ht hr hu hm (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h s (show s < t from hs).le)
  linarith only [htime,spatial_bound ht (h t le_rfl) hu hm]

end Deform

end Isotropic

end Paper
end AncientKRF
end
