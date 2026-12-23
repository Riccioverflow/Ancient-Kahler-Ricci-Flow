import FullKRF.PicParallelNull
import KRFRank.SpectralUniform

/-! # Transport of the null-plane obstruction to every point of a connected slice -/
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

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
variable [NeZero n] [ConnectedSpace M]

section
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Metric.SolutionBasic

theorem join_points (hc : RiemannianMetricComplete G) (x y : M) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ,ℝ) Iₙ ∞ γ ∧ γ 0 = x ∧ γ 1 = y := by
  let : NeZero (Module.finrank ℝ Eₙ) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace Iₙ y) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle Eₙ (fun y : M => TangentSpace Iₙ y) :=
    ⟨⟨G.inner,G.contMDiff.continuous,by intro y u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric Iₙ M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric Iₙ M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := Iₙ) G := fun z w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm G z w
  obtain ⟨v,hv,_⟩ := hopf_rinow_expMapIntrinsic_surjective_of_complete_metric G hc x y
  let γ := Intrinsic.Geodesic.intrinsicGeodesic G hE x v
  have h₀ : γ 0 = x := Intrinsic.Geodesic.intrinsicGeodesic_zero G hE x v
  have h₁ : γ 1 = y := hv
  exact ⟨γ,Intrinsic.Geodesic.intrinsicGeodesic_contMDiff G hE x v,h₀,h₁⟩

end
theorem ParallelNull.between (h : ParallelNull G) (hc : RiemannianMetricComplete G)
    (x y : M) : ∃ A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y, PreservesZero G A := by
  obtain ⟨γ,hγ,h₀,h₁⟩ := join_points hc x y
  subst x
  subst y
  exact ⟨_,h hγ zero_lt_one⟩

theorem ParallelNull.everywhere (h : ParallelNull G) (hc : RiemannianMetricComplete G)
    (hu : Balanced G u v) (hz : sec G u v = 0) (y : M) :
    ∃ p q : TangentSpace Iₙ y × TangentSpace Iₙ y, Balanced G p q ∧ sec G p q = 0 := by
  obtain ⟨A,ha⟩ := h.between hc x y
  exact ⟨_,_,ha.balanced hu,(ha.null _ _).mpr hz⟩

omit [NeZero n] in
theorem Jacobi.restricted_everywhere [NoncompactSpace M] (h : RealKappa F κ)
    (hi : F.IsTypeI) (hn : Nonflat F) (ht : t < 0) (y : M) : Jacobi.RestrictedAction (gₜ) y := by
  have hd := hn.two_le
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,a,b,hg,he⟩ := noncompact_null_row h hi hn ht
  have hp : ParallelNull (gₜ) := by
    intro γ hγ b hb
    exact flow_parallel_null h.pic ht hγ hb
  obtain ⟨A,ha⟩ := hp.between (F.complete t ht.le) x y
  refine Jacobi.flow_restricted h.pic ht ((ha.real a b).mpr ?_) ?_
  · rw [paperRm,eq_inner_riem,he,map_zero,neg_zero]
  rwa [ha.metric,ha.metric,ha.metric]



end Deform

end Isotropic

end Paper
end AncientKRF
end
