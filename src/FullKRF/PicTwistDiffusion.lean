import FullKRF.PicRowAgree
import FullKRF.PicTwist
import FullKRF.PicMotion

/-! # Invariance of the diffusion term at a Kähler slice of a weakly PIC₂ flow -/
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

omit [SigmaCompactSpace M] in
theorem null_kahler (hk : IsKahler G J) (a b : Tx) :
    sec G (x := x) (a,𝕁 a) (b,𝕁 b) = 0 := by
  have h := hk.identities x
  have hm : Paired 𝕋 (a,𝕁 a) (b,𝕁 b) := by
    intro p q
    exact ⟨(h.invariant a b p q).symm,neg_eq_iff_eq_neg.mp (h.moveJ a b p q).symm⟩
  exact congrArg Complex.re ((paired_iff (Eternal.algebraic G x)).mp hm (a,𝕁 a) (b,𝕁 b))

variable [CompactSpace M] [NeZero n]

theorem lap_invariant (hk : IsKahler G J) (hp : ParallelNull G) (hr : AllNullRows G)
    (a b c d : Tx) :
    roughLap0SField G (metricRm04 G) x (vec4 (𝕁 a) (𝕁 b) c d) =
    roughLap0SField G (metricRm04 G) x (vec4 a b c d) := by
  have he : Agree G (metricRm04 G) (x := x) (vec4 a b c d) (vec4 (𝕁 a) (𝕁 b) c d) := by
    intro y A ha
    have hm (p q : Tx) : (fun i => A (vec4 (I := Iₙ) p q c d i)) =
        vec4 (I := Iₙ) (A p) (A q) (A c) (A d) := by
      funext i; fin_cases i <;> rfl
    rw [hm,hm]
    have hv := ((ha.preserves hp).null (a,𝕁 a) (b,𝕁 b)).mpr (null_kahler hk a b)
    have hh := (paired_iff (Eternal.algebraic G y)).mpr (hr y _ _ hv)
    exact neg_injective (hh (A c) (A d)).1
  have hv (w : Tx) (z : Fin 4 → Tx) :
      metricTraceInput (I := Iₙ) w w z = Fin.cons w (Fin.cons w z) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  obtain ⟨E,hE⟩ := exists_orthonormal_basis G x
  unfold roughLap0SField covDiv0SField
  rw [metricTraceFirstTwoField_apply_orthonormal_basis _ E hE,
    metricTraceFirstTwoField_apply_orthonormal_basis _ E hE]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hv,hv]
  exact ((he.prepend _).derivative _).symm

end FixedTwist

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
