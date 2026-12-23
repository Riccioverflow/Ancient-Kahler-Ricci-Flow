import FullKRF.PicMovingFrame
import FullKRF.TensorTopology
import FullKRF.EinsteinBack
import KRFRank.ActionTensor

/-! # The covariant four-tensor associated to an endomorphism-valued bilinear form -/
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

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.TensorField
open TensorNorm

def bundleForm (G : SmoothRiemannianMetric Iₙ M)
    (D : ∀ x : M, Operator (TangentSpace Iₙ x)) (x₀ : M) : Tensor0SSpace 4 Iₙ x₀ where
  toFun v := G.inner x₀ (D x₀ (v 0) (v 1) (v 2)) (v 3)
  map_update_add' := by
    let naturalEq : DecidableEq (Fin 4) := inferInstance
    intro dec v i y z
    have he := Subsingleton.elim dec naturalEq
    subst dec
    fin_cases i <;> simp [Function.update,LinearMap.add_apply]
  map_update_smul' := by
    let naturalEq : DecidableEq (Fin 4) := inferInstance
    intro dec v i r y
    have he := Subsingleton.elim dec naturalEq
    subst dec
    fin_cases i <;> simp [Function.update,LinearMap.smul_apply,smul_eq_mul]
  cont := by
    have hv (i : Fin 4) : Continuous (fun v : Fin 4 → TangentSpace Iₙ x₀ => v i) := continuous_apply i
    have hd : Continuous (fun v : Fin 4 → TangentSpace Iₙ x₀ => D x₀ (v 0) (v 1) (v 2)) :=
      continuous_iff_continuousAt.mpr fun v =>
        apply_tendsto (apply_tendsto (apply_tendsto tendsto_const_nhds ((hv 0).tendsto v))
          ((hv 1).tendsto v)) ((hv 2).tendsto v)
    exact ((G.inner x₀).continuous.comp hd).clm_apply (hv 3)

omit [SigmaCompactSpace M] [T2Space M] in
theorem bundleForm_apply (G : SmoothRiemannianMetric Iₙ M)
    (D : ∀ x : M, Operator (TangentSpace Iₙ x)) (x : M) (z : Fin 4 → TangentSpace Iₙ x) :
    bundleForm G D x z = G.inner x (D x (z 0) (z 1) (z 2)) (z 3) := rfl

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
