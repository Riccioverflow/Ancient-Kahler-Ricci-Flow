import FullKRF.PicComparisonFrame
import FullKRF.PicEndpoint

/-! # The elliptic reaction identity in a fixed orthonormal frame -/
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

open Simons Simons.Reaction
open scoped RealInnerProductSpace
variable {P₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x} {c : ℝ}
local notation "e₀" => stdOrthonormalBasis ℝ Eₙ
local notation "soV" => generators (innerₗ Eₙ)
local notation "Curv" => Rigidity.Operator Eₙ

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open KahlerIdentities TensorNorm
omit [SigmaCompactSpace M]

theorem IsFrame.nonnegative (h : IsFrame G (x := x) P₀)
    (hw : PIC2 (paperRm G x)) : weak e₀ (back P₀ (operator G x)) := by
  intro p _
  let a := Isotropic.lift e₀ p.1
  let b := Isotropic.lift e₀ p.2
  have ht := sec_nonneg hw (P₀ a.1,P₀ a.2) (P₀ b.1,P₀ b.2)
  change 0 ≤ (extendCurvature (form (back P₀ (operator G x))) (starVec a) (starVec b) a b).re
  simp only [sec,extendCurvature,extendPair,starVec,h.form_eq,map_neg] at ht ⊢
  exact ht

theorem IsFrame.quadratic (h : IsFrame G (x := x) P₀) (a b u v : Eₙ) :
    2 * curvatureQuadraticCombination G (metricRm04 G) x (vec4 (P₀ a) (P₀ b) (P₀ u) (P₀ v)) =
      form (Simons.Reaction.Q e₀ (back P₀ (operator G x))) a b u v := by
  rw [total_Q (full_system Eₙ) h.curv e₀,Sectional.polar_combination G x _ h.orth,
    Finset.sum_comm]
  simp only [total,term,h.form_eq]
  rfl

theorem IsFrame.equation (h : IsFrame G (x := x) P₀) (he : TwoPlanes.Einstein G c)
    (hc : 0 < c) {H : Submodule ℝ (Module.End ℝ (EuclideanSpace ℝ (Fin n)))}
    (hr : Simons.Curvature H (back P₀ (operator G x))) (a b u v : Eₙ) :
    roughLap0SField G (metricRm04 G) x (vec4 (P₀ a) (P₀ b) (P₀ u) (P₀ v)) =
      form (field e₀ H c (back P₀ (operator G x))) a b u v := by
  have hm : metricRm04 G x (vec4 (P₀ a) (P₀ b) (P₀ u) (P₀ v)) =
      -form (back P₀ (operator G x)) a b u v := by
    rw [h.form_eq,paperRm,neg_neg,metricRm04_apply]
    rfl
  rw [static_eq he hc,h.quadratic,hm,field_eq hr]
  simp only [form,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_left,real_inner_smul_left]
  ring

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
