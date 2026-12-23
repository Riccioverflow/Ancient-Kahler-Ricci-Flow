import FullKRF.PicNullEverywhere
import FullKRF.PicRotationScalar
import FullKRF.ShrinkInduction

/-! # A single point with all plane rotations suffices for compact shrinker symmetry -/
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

open Jacobi
variable [NeZero n] [ConnectedSpace M]

theorem ParallelNull.strict_at_one (h : ParallelNull G)
    (hc : RiemannianMetricComplete G) (hp : ∀ y, PIC2 (paperRm G y))
    (hn : ∀ u v : Cx, Balanced G u v → sec G u v ≠ 0) : StrictPIC2 G := by
  intro y p q hu
  refine lt_of_le_of_ne (sec_nonneg (hp y) _ _) ?_
  intro hz
  obtain ⟨u,v,hb,he⟩ := h.everywhere hc hu hz.symm x
  exact hn u v hb he

theorem ParallelNull.strict_rotations (h : ParallelNull G)
    (hc : RiemannianMetricComplete G) (hp : ∀ y, PIC2 (paperRm G y))
    (hr : NullRows G x) (hk : RotationHolonomy G x) (hs : 0 < metricScalarAt G x) :
    StrictPIC2 G :=
  h.strict_at_one (x := x) hc hp (fun _ _ hu hz => hs.ne'
    ((hk.rotations h).scalar_zero hr hu hz))

theorem flow_rotations_strict (h : WeakPIC2 F) (ht : t < 0)
    (hk : RotationHolonomy (gₜ) x) (hs : 0 < metricScalarAt (gₜ) x) :
    StrictPIC2 (gₜ) := by
  have ha : ParallelNull (gₜ) := by
    intro γ hγ b hb
    exact flow_parallel_null h ht hγ hb
  exact ha.strict_rotations (F.complete t ht.le) (h t ht.le)
    (fun _ _ hz => flow_null h ht hz) hk hs

theorem shrinker_rotations_strict {f : C^∞⟮Iₙ,M;ℝ⟯}
    (h : RicciShrinker G f) (hp : ∀ z, PIC2 (paperRm G z))
    (hk : RotationHolonomy G x) (hs : 0 < metricScalarAt G x) : StrictPIC2 G := by
  have ha : ParallelNull G := by
    intro γ hγ b hb
    exact shrinker_parallel_null h hp hγ hb
  have hr : NullRows G x := fun _ _ hz => shrinker_null h hp hz
  exact ha.strict_rotations h.complete hp hr hk hs

end Deform
end Isotropic

open Isotropic Isotropic.Deform Isotropic.Deform.Jacobi
namespace CompactShrink

theorem symmetric_rotations (C : CompactShrink.{u} n) {x : C.X}
    (hk : RotationHolonomy C.g x) : GlobalSymmetry C.g := by
  by_cases hd : n ≤ 3
  · exact C.symmetric_low hd
  let : NeZero n := ⟨by omega⟩
  exact C.symmetric_strict (by omega) (strict_iff.mpr
    (shrinker_rotations_strict C.soliton C.pic hk (C.scal_pos x)))

theorem Obstruction.no_rotations {C : CompactShrink.{u} n} (h : C.Obstruction)
    (x : C.X) : ¬ RotationHolonomy C.g x := by
  intro hk
  have hd := h.high
  let : NeZero n := ⟨by omega⟩
  obtain ⟨y,u,v,hu,hz,_⟩ := h.null
  exact (shrinker_rotations_strict C.soliton C.pic hk (C.scal_pos x) y u v hu).ne' hz

end CompactShrink

end Paper
end AncientKRF
end
