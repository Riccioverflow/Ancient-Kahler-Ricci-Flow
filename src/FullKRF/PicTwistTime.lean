import FullKRF.PicTwistReaction
import FullKRF.PicTwistDiffusion
import FullKRF.PicParallelNull
import FullKRF.PicRicciMotion

/-! # The time derivative respects the complex structure of each Kähler slice -/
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

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.TensorField.Coordinates
open ComplexStructure
namespace FixedTwist
local notation "𝕁" => J x
local notation "𝕋" => paperRm G x

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic

omit [SigmaCompactSpace M] in
theorem drift_invariant (hk : IsKahler G J) (a b c d : Tx) :
    ricciDrift G x (vec4 (𝕁 a) (𝕁 b) c d) = ricciDrift G x (vec4 a b c d) := by
  have hi (p q r s : Tx) : metricRm04At G x (vec4 (𝕁 p) (𝕁 q) r s) =
      metricRm04At G x (vec4 p q r s) := neg_injective ((hk.identities x).invariant p q r s)
  rw [ricciDrift_apply,ricciDrift_apply]
  simp only [sharp_eq_raised,hk.ricci_commutes,hi]

variable [CompactSpace M] [NeZero n]

theorem time_invariant (h : WeakPIC2 F) (ht : t < 0) (hk : IsKahler (gₜ) J)
    (a b c d : Tx) :
    HasDerivAt (fun s => paperRm (F.S.metric s) x (𝕁 a) (𝕁 b) c d -
      paperRm (F.S.metric s) x a b c d) 0 t := by
  have H (p q : Tx) : HasDerivAt (fun s => paperRm (F.S.metric s) x p q c d)
      (-(roughLap0SField (gₜ) (metricRm04 (gₜ)) x (vec4 p q c d) -
        2 * curvatureQuadraticCombination (gₜ) (metricRm04 (gₜ)) x (vec4 p q c d) -
        ricciDrift (gₜ) x (vec4 p q c d))) t :=
    (riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x (vec4 p q c d)).neg
  refine ((H (𝕁 a) (𝕁 b)).sub (H a b)).congr_deriv ?_
  have hp : ParallelNull (gₜ) := by
    intro γ hγ s hs
    exact flow_parallel_null h ht hγ hs
  have hr : AllNullRows (gₜ) := fun _ _ _ => flow_null h ht
  rw [lap_invariant hk hp hr,reaction_invariant hk,drift_invariant hk,sub_self]

theorem time_skew (h : WeakPIC2 F) (ht : t < 0) (hk : IsKahler (gₜ) J)
    (a b c d : Tx) :
    HasDerivAt (fun s => paperRm (F.S.metric s) x (𝕁 a) b c d +
      paperRm (F.S.metric s) x a (𝕁 b) c d) 0 t := by
  have he := (time_invariant h ht hk a (𝕁 b) c d).neg
  rw [neg_zero] at he
  apply he.congr_of_eventuallyEq
  filter_upwards with s
  simp only [Pi.neg_apply,hk.square,neg₂ (Eternal.algebraic _ _)]
  ring

end FixedTwist

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
