import FullKRF.PicWindowPlanes
import FullKRF.PicWindowFloor

/-! # Reaction at a spacetime maximum of arbitrary height -/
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


open DifferentialGeometry.Analysis.Parabolic
variable {a c : ℝ} {D : ℝ → ℝ → ℂ → Prop}

def BoundedBy (D : ℝ → ℝ → ℂ → Prop) (G : SmoothRiemannianMetric Iₙ M) (a b c L : ℝ) :=
  ∀ x : M, ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    accepts D G u v → upper G a b c u v ≤ L

theorem time_at_max (ht : t < 0) (hr : RealPropagation.RicNonneg (gₜ) x)
    (hu : accepts D (gₜ) u v) (hz : upper (gₜ) a b c u v = L)
    (hp : ∀ᶠ s in 𝓝[<] t, BoundedBy D (F.S.metric s) a b c L) :
    0 ≤ spatial F.S t a b c u v + source (gₜ) a b c u v := by
  obtain ⟨P⟩ := F.past_gauge
  have hx := (speed P ht hr a b c u v).neg
  have he (s : ℝ) : starVec (travel P t s u) = travel P t s (starVec u) := by
    simp [starVec,travel,move]
  have h := deriv_nonpos_of_eventually_le_left hx.differentiableAt (by
    filter_upwards [hp,self_mem_nhdsWithin] with s hs hs'
    have hst := (show s < t from hs').le.trans ht.le
    simp only [Pi.neg_apply,travel_self,hz,neg_le_neg_iff]
    apply hs
    rw [accepts,he,travel_mag P ht.le hst,travel_mag P ht.le hst,travel_bil P ht.le hst]
    exact hu)
  rw [hx.deriv] at h
  exact neg_nonpos.mp h


omit [SigmaCompactSpace M] in
theorem along_at_max (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (z w : TangentSpace Iₙ (γ 0) × TangentSpace Iₙ (γ 0))
    (hf : Regular G (γ 0) (metricScalarAt G)) (hs : BoundedBy D G a b c L)
    (hu : accepts D G z w) (hm : upper G a b c z w = L) :
    hess G a b c z w (mfderiv Iᵣ Iₙ γ 0 (1:ℝ)) ≤ 0 := by
  obtain ⟨A,ha,hA⟩ := transport G hγ z.1
  obtain ⟨B,hb,hB⟩ := transport G hγ z.2
  obtain ⟨C,hc,hC⟩ := transport G hγ w.1
  obtain ⟨D,hd,hD⟩ := transport G hγ w.2
  have hh := second_add
    (second_add (scale_second a (second_value hγ hgeo hA hB hC hD))
      (scale_second b (second_add (second_add (second_ric hγ hgeo hA) (second_ric hγ hgeo hB))
        (second_add (second_ric hγ hgeo hC) (second_ric hγ hgeo hD)))))
    (scale_second c (Orthogonal.scalar_second hγ hgeo hf))
  rw [ha,hb,hc,hd,Prod.mk.eta,Prod.mk.eta] at hh
  apply hh.nonpos
  change ∀ᶠ t in 𝓝 (0:ℝ), upper G a b c (A t,B t) (C t,D t) ≤
    upper G a b c (A 0,B 0) (C 0,D 0)
  rw [ha,hb,hc,hd,Prod.mk.eta,Prod.mk.eta,hm]
  filter_upwards [Orthogonal.inner_near hγ hA hA,Orthogonal.inner_near hγ hB hB,
    Orthogonal.inner_near hγ hC hC,Orthogonal.inner_near hγ hD hD,
    Orthogonal.inner_near hγ hA hC,Orthogonal.inner_near hγ hA hD,
    Orthogonal.inner_near hγ hB hC,Orthogonal.inner_near hγ hB hD]
    with t e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈
  apply hs
  simp only [accepts,mag,bil,starVec,map_neg,neg_apply,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,ha,hb,hc,hd]
  simpa only [accepts,mag,bil,starVec,map_neg,neg_apply] using hu


variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]

theorem hess_at_max (hc : RiemannianMetricComplete G)
    (hf : Regular G x (metricScalarAt G)) (hs : BoundedBy D G a b c L)
    (hu : accepts D G u v) (hm : upper G a b c u v = L)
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
  have hm' : upper G a b c (x := γ 0) u v = L :=
    (congrArg (fun p : M => upper G a b c (x := p) u v) h₀).trans hm
  have hh := along_at_max (intrinsicGeodesic_contMDiff G hE x w)
    (intrinsicGeodesic_isGeodesic G hE x w) u v hf' hs hu' hm'
  let Q (p : M) (z : EuclideanSpace ℝ (Fin n)) := hess G a b c (x := p) u v z
  exact (congrArg₂ Q h₀ hv).symm.trans_le hh

theorem spatial_at_max (ht : t < 0) (hs : BoundedBy D (gₜ) a b c L)
    (hu : accepts D (gₜ) u v) (hm : upper (gₜ) a b c u v = L) :
    spatial F.S t a b c u v ≤ 0 := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis (gₜ) x
  have hh := linearMap_trace_eq_sum_inv_inner_apply (gₜ) x e _
    (metricInverseInBasis_identity_of_orthonormal (gₜ) e he)
    (leviCivitaConnection (gₜ) (gradientFun (gₜ) (F.S.scalar t)) x).toLinearMap
  simp [identityInvMetric,diagonalInvMetric] at hh
  have hb := hess_at_max (F.complete t ht.le) (scalar_regular F ht x) hs hu hm
  have hsum := Finset.sum_nonpos (s := Finset.univ) fun i _ => hb (e i)
  simp only [hess,hessRho,combine,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sum_ric he] at hsum
  rw [spatial,value_real]
  unfold roughLap0SField covDiv0SField laplacian divergence
  rw [hh]
  simp only [combine,metricTraceFirstTwoField_apply_orthonormal_basis _ e he]
  exact hsum


theorem source_at_max {r : ℝ} (ht : t < 0) (hr : RealPropagation.RicNonneg (gₜ) x)
    (hu : accepts D (gₜ) u v) (hm : upper (gₜ) a b c u v = L)
    (hrt : r < t) (h : ∀ s ∈ Icc r t, BoundedBy D (F.S.metric s) a b c L) :
    0 ≤ source (gₜ) a b c u v := by
  have htime := time_at_max (F := F) ht hr hu hm (by
    filter_upwards [Ioo_mem_nhdsLT hrt] with s hs
    exact h s ⟨hs.1.le,hs.2.le⟩)
  linarith only [htime,spatial_at_max ht (h t ⟨hrt.le,le_rfl⟩) hu hm]

end Deform
end Isotropic

end Paper
end AncientKRF
end
