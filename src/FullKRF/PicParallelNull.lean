import FullKRF.PicBarrierTransport
import FullKRF.PicRestricted
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv

/-! # The real and complex null sets are parallel on ancient flows and shrinkers -/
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

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {y : M}

structure PreservesZero (G : SmoothRiemannianMetric Iₙ M)
    (A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y) : Prop where
  metric : ∀ v w, G.inner y (A v) (A w) = G.inner x v w
  null : ∀ u v : TangentSpace Iₙ x × TangentSpace Iₙ x,
    sec G (x := y) (A u.1,A u.2) (A v.1,A v.2) = 0 ↔ sec G u v = 0

def ParallelNull (G : SmoothRiemannianMetric Iₙ M) : Prop :=
  ∀ {γ : ℝ → M} (hγ : ContMDiff Iᵣ Iₙ ∞ γ) {b : ℝ} (hb : 0 < b),
    PreservesZero G (parallelTransportLinearEquivOnIcc G γ (hγ.of_le (by decide)) hb)

omit [SigmaCompactSpace M] in
theorem PreservesZero.real {A : Tx ≃ₗ[ℝ] TangentSpace Iₙ y} (h : PreservesZero G A)
    (v w : Tx) :
    paperRm G y (A v) (A w) (A v) (A w) = 0 ↔ paperRm G x v w v w = 0 := by
  simpa only [map_zero,real_sec] using h.null (v,0) (w,0)

omit [SigmaCompactSpace M] [T2Space M] in
theorem PreservesZero.balanced {A : Tx ≃ₗ[ℝ] TangentSpace Iₙ y}
    (h : PreservesZero G A) (hu : Balanced G u v) :
    Balanced G (x := y) (A u.1,A u.2) (A v.1,A v.2) := by
  constructor
  · simpa only [mag,h.metric] using hu.first
  · simpa only [mag,h.metric] using hu.second
  simpa only [bil,starVec,map_neg,neg_apply,h.metric] using hu.perp

variable [NeZero n]
theorem flow_parallel_null (h : WeakPIC2 F) (ht : t < 0) : ParallelNull (gₜ) := by
  intro γ hγ b hb
  let hc : ContMDiff Iᵣ Iₙ (2 : ℕ∞) γ := hγ.of_le (by decide)
  refine ⟨parallelTransportLinearEquivOnIcc_inner _ _ _ _,fun u v => ?_⟩
  have hw (w : TangentSpace Iₙ (γ 0)) (r : ℝ) (hr : r ∈ Icc 0 b) :
      Stationary (gₜ) γ (parallelTransportSectionOnIcc (gₜ) γ hc hb w) r :=
    ⟨parallelTransportSectionOnIcc_differentiableAt _ _ _ _ _ hr,
     parallelTransportSectionOnIcc_covDerivAlong _ _ _ _ _ hr⟩
  simpa only [parallelTransportSectionOnIcc_initial,parallelTransportLinearEquivOnIcc_apply] using
    Barrier.null_transport h ht hγ hb (hw u.1) (hw u.2) (hw v.1) (hw v.2) b ⟨hb.le,le_rfl⟩

theorem shrinker_parallel_null [ConnectedSpace M] {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ z, PIC2 (paperRm G z)) : ParallelNull G := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace Iₙ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  rw [← h.ancient_slice]
  intro γ hγ b hb
  exact flow_parallel_null (t := -(1/2)) (h.ancient_pic hp) (by norm_num) hγ hb


end Deform

end Isotropic

end Paper
end AncientKRF
end
