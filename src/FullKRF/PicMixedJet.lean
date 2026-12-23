import FullKRF.PicMixedAlong

/-! # The first curvature derivative on pairs of real null planes sharing one vector -/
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


theorem through_geodesic [NeZero n] (hc : RiemannianMetricComplete G) (w : Tx) :
    ∃ γ : ℝ → M, ContMDiff Iᵣ Iₙ ∞ γ ∧ IsGeodesic (I := Iₙ) G γ ∧ γ 0 = x ∧
      (mfderiv Iᵣ Iₙ γ 0 (1:ℝ) : EuclideanSpace ℝ (Fin n)) = w := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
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

  exact ⟨γ,intrinsicGeodesic_contMDiff G hE x w,intrinsicGeodesic_isGeodesic G hE x w,h₀,hv⟩

variable [NeZero n] {p w z : TangentSpace (𝓡 n) x}

theorem mixed_real (h : WeakPIC2 F) (ht : t < 0)
    (hw : paperRm (gₜ) x p w p w = 0) (y d : Tx) :
    dRm (gₜ) x y p w d w = 0 := by
  obtain ⟨γ,hγ,hgeo,rfl,hy⟩ := through_geodesic (F.complete t ht.le) y
  change mfderiv Iᵣ Iₙ γ 0 (1:ℝ) = y at hy
  subst y
  obtain ⟨P,rfl,hP⟩ := transport (gₜ) hγ p
  obtain ⟨W,rfl,hW⟩ := transport (gₜ) hγ w
  obtain ⟨D,rfl,hD⟩ := transport (gₜ) hγ d
  exact mixed_real_along h ht hγ hgeo hP hW hD hw

theorem mixed_imaginary (h : WeakPIC2 F) (ht : t < 0)
    (hw : paperRm (gₜ) x p w p w = 0) (hz : paperRm (gₜ) x p z p z = 0) (y d : Tx) :
    dRm (gₜ) x y p w d z = dRm (gₜ) x y p z d w := by
  obtain ⟨γ,hγ,hgeo,rfl,hy⟩ := through_geodesic (F.complete t ht.le) y
  change mfderiv Iᵣ Iₙ γ 0 (1:ℝ) = y at hy
  subst y
  obtain ⟨P,rfl,hP⟩ := transport (gₜ) hγ p
  obtain ⟨W,rfl,hW⟩ := transport (gₜ) hγ w
  obtain ⟨Z,rfl,hZ⟩ := transport (gₜ) hγ z
  obtain ⟨D,rfl,hD⟩ := transport (gₜ) hγ d
  exact mixed_imaginary_along h ht hγ hgeo hP hW hZ hD hw hz

omit [SigmaCompactSpace M] [NeZero n] in
theorem d_add_right (G : SmoothRiemannianMetric Iₙ M) (y a b c d e : Tx) :
    dRm G x y a (b+c) d e = dRm G x y a b d e + dRm G x y a c d e := by
  rw [dRm_skew,dRm_add,dRm_skew G x y a b,dRm_skew G x y a c,neg_add]

theorem common_null (h : WeakPIC2 F) (ht : t < 0)
    (hw : paperRm (gₜ) x p w p w = 0) (hz : paperRm (gₜ) x p z p z = 0) (y d : Tx) :
    dRm (gₜ) x y p w d z = 0 := by
  have ha := Eternal.algebraic (gₜ) x
  have hs : paperRm (gₜ) x p (w+z) p (w+z) = 0 := by
    rw [ha.anti_first,ha.add_left,ha.anti_first w,ha.anti_first z,
      real_flow_null h ht hw,real_flow_null h ht hz]
    ring
  have hh := mixed_real h ht hs y d
  rw [d_add_right,dRm_pair,dRm_pair (gₜ) x y p z,d_add_right,d_add_right,
    dRm_pair (gₜ) x y d w p w,dRm_pair (gₜ) x y d z p w,
    dRm_pair (gₜ) x y d w p z,dRm_pair (gₜ) x y d z p z] at hh
  linarith only [hh,mixed_real h ht hw y d,mixed_real h ht hz y d,mixed_imaginary h ht hw hz y d]


end Deform

end Isotropic

end Paper
end AncientKRF
end
