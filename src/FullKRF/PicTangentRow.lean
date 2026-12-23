import FullKRF.AxisNormal
import FullKRF.PicAgree
import FullKRF.PicRicPair

/-! # Infinitesimal action of the curvature on every complex null row -/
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

open ComplexStructure
local notation "Rₓ" => CurvatureTrace.operator G x

omit [SigmaCompactSpace M] in
theorem curvature_sum (a b u v z w : Tx) :
    (∑ i, metricRm04 G x (Function.update (vec4 u v z w) i
      (riemannOp (metricCov G) x a b (vec4 (I := Iₙ) u v z w i)))) =
      -paperRm G x (Rₓ a b u) v z w + -paperRm G x u (Rₓ a b v) z w +
      -paperRm G x u v (Rₓ a b z) w + -paperRm G x u v z (Rₓ a b w) := by
  have h0 (t : Tx) : Function.update (vec4 (I := 𝓡 n) u v z w) 0 t =
      (vec4 (I := 𝓡 n) t v z w) := by funext i; fin_cases i <;> rfl
  have h1 (t : Tx) : Function.update (vec4 (I := 𝓡 n) u v z w) 1 t =
      (vec4 (I := 𝓡 n) u t z w) := by funext i; fin_cases i <;> rfl
  have h2 (t : Tx) : Function.update (vec4 (I := 𝓡 n) u v z w) 2 t =
      (vec4 (I := 𝓡 n) u v t w) := by funext i; fin_cases i <;> rfl
  have h3 (t : Tx) : Function.update (vec4 (I := 𝓡 n) u v z w) 3 t =
      (vec4 (I := 𝓡 n) u v z t) := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_four,h0,h1,h2,h3]
  simp only [paperRm,neg_neg]
  rfl

variable [NeZero n] [CompactSpace M]
theorem tangent_row (hp : ParallelNull G) (hr : ∀ y, NullRows G y)
    (hz : sec G u v = 0) (a b : Tx) :
    TangentRow (paperRm G x) u v (Rₓ a b) := by
  intro z w
  have he : Agree G (metricRm04 G) (x := x) (vec4 u.1 v.1 z w) (vec4 u.2 v.2 z w) := by
    intro y A ha
    have hm (p q : Tx) : (fun i => A (vec4 (I := Iₙ) p q z w i)) =
        vec4 (I := Iₙ) (A p) (A q) (A z) (A w) := by
      funext i; fin_cases i <;> rfl
    rw [hm,hm]
    have hv := ((ha.preserves hp).null u v).mpr hz
    have hh := (paired_iff (Eternal.algebraic G y)).mpr (hr y _ _ hv)
    exact neg_injective (hh (A z) (A w)).1
  have hh := he.commutator a b
  have hv := (paired_iff (Eternal.algebraic G x)).mpr (hr x u v hz)
  rw [curvature_sum,curvature_sum,(hv (Rₓ a b z) w).1,(hv z (Rₓ a b w)).1] at hh
  linarith only [hh]

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
