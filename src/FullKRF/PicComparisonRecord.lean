import FullKRF.PicComparisonObservable
import FullKRF.PicComparisonSupport

/-! # Recovering the operator continuously from frame evaluations -/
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

open Harnack.Local
local notation "Frames" => (Fin rnk → Eₙ)
local notation "Idx" => Fin rnk
variable {Y : Type*} [TopologicalSpace Y]

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla TensorNorm
local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 4
local notation "InChart" => (M × Frames)

open KahlerIdentities

def record (B : B₄) (x : M) (v : Idx → TangentSpace Iₙ x) : Curv :=
  (Simons.Reaction.entries e₀).leftInverse (fun i => B x (fun a => v (i a)))

omit [SigmaCompactSpace M] [T2Space M] in
theorem observable_record (B : B₄) : Observable (n := n) (record B) := by
  intro X
  exact (Simons.Reaction.entries e₀).leftInverse.continuous_of_finiteDimensional.comp
    (continuous_pi fun i => observable_tensor B i X)

omit [SigmaCompactSpace M] [T2Space M] in
theorem record_as (B : B₄) {T : Operator Tx}
    (hb : ∀ z, B x z = G.inner x (T (z 0) (z 1) (z 2)) (z 3))
    (hf : IsFrame G (x := x) P₀) :
    record B x (fun i => P₀ (e₀ i)) = back P₀ T := by
  have h (i : Fin 4 → Idx) :
      B x (fun a => P₀ (e₀ (i a))) = Simons.Reaction.entries e₀ (back P₀ T) i := by
    change _ = ⟪back P₀ T (e₀ (i 0)) (e₀ (i 1)) (e₀ (i 2)),e₀ (i 3)⟫
    rw [← hf,back_apply,LinearEquiv.apply_symm_apply,hb]
  exact (congrArg (Simons.Reaction.entries e₀).leftInverse (funext h)).trans (recover e₀ _)

omit [SigmaCompactSpace M] in
theorem record_curvature (hf : IsFrame G (x := x) P₀) :
    record (metricRm04 G) x (fun i => P₀ (e₀ i)) = back P₀ (operator G x) := by
  refine record_as _ ?_ hf
  intro z
  have eq : z = vec4 (I := Iₙ) (z 0) (z 1) (z 2) (z 3) := by
    funext i; fin_cases i <;> rfl
  rw [eq,metricRm04_apply]
  exact (eq_inner_riem G x (z 0) (z 1) (z 2) (z 3)).trans (G.symm _ _ _)


end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
