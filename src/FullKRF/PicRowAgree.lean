import FullKRF.PicRowSlots
import FullKRF.AxisRows

/-! # Vanishing on parallel null planes at every order -/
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

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open RicciIdentity.Tensor0S
variable {k : ℕ}
    {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) (k+2)}
    {r : Fin k → TangentSpace (𝓡 n) x}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞)

namespace Rows


open ComplexStructure
variable [NeZero n] [CompactSpace M]

theorem Jet.agree (h : Jet G B) (hp : ParallelNull G) (hr : ∀ y, NullRows G y)
    (hz : sec G u v = 0) (r : Fin k → Tx) :
    Agree G B (x := x) (slots r u.1 v.1) (slots r u.2 v.2) := by
  induction h with
  | base =>
    intro y A ha
    have hm (p q : Tx) : (fun i => A (slots r p q i)) =
        vec4 (I := Iₙ) (A (r 0)) (A (r 1)) (A p) (A q) := by
      funext i; fin_cases i <;> rfl
    rw [hm,hm]
    have hv := ((ha.preserves hp).null u v).mpr hz
    have hh := (paired_iff (Eternal.algebraic G y)).mpr (hr y _ _ hv)
    have he := (hh (A (r 0)) (A (r 1))).1
    rw [(Eternal.algebraic G y).pair_swap, (Eternal.algebraic G y).pair_swap _ _ (A (r 0))] at he
    exact neg_injective he
  | step h ih =>
    rw [← Fin.cons_self_tail r,slots_cons,slots_cons]
    exact (ih (Fin.tail r)).prepend _

theorem on_null (hp : ParallelNull G) (hr : ∀ y, NullRows G y)
    (hz : sec G u v = 0) {f : Tx → Tx → ℝ} (hf : f ∈ space G x) :
    f u.1 v.1 = f u.2 v.2 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,B,h,r,rfl⟩ := hf
    exact h.agree hp hr hz r _ _ (Transport.refl x)
  | zero => rfl
  | add f g _ _ ih jh => simp only [Pi.add_apply,ih,jh]
  | smul c f _ ih => simp only [Pi.smul_apply,ih]

end Rows

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
