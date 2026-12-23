import FullKRF.PicComparisonStationary
import FullKRF.PicComparisonJets

/-! # First and second variations of scalar linear combinations of curvature entries -/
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

open TensorNorm DualSlice
namespace Reference
variable {C : Reference G}
local notation "Test" => Curv →L[ℝ] ℝ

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

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {γ : ℝ → M} {V : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open TensorNabla.Regularity
local notation "Words" => (Fin 4 → Idx)
local notation "Row" => (Words → ℝ)
local notation "Rows" => (Idx → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1)
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯

def evaluation (G : SmoothRiemannianMetric Iₙ M) (a : Row) (x : M)
    (v : Idx → TangentSpace Iₙ x) : ℝ :=
  ∑ i, a i * metricRm04 G x (fun j => v (i j))

def acceleration (G : SmoothRiemannianMetric Iₙ M) (a : Row) (x : M)
    (v : Idx → TangentSpace Iₙ x) (w : TangentSpace Iₙ x) : ℝ :=
  ∑ i, a i * metricNabla0S G (metricNabla0S G (metricRm04 G)) x
    (metricTraceInput (I := Iₙ) w w (fun j => v (i j)))

def Represents (a : Row) (p : Test) : Prop :=
  ∀ T, p T = ∑ i, a i * Simons.Reaction.entries e₀ T i

omit [SigmaCompactSpace M] in
theorem Represents.eval {a : Row} {p : Test} (ha : Represents a p)
    (hf : IsFrame G (x := x) P₀) :
    evaluation G a x (fun i => P₀ (e₀ i)) = p (back P₀ (operator G x)) := by
  rw [ha]
  refine Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_
  have he : (fun j => P₀ (e₀ (i j))) = vec4 (I := Iₙ)
      (P₀ (e₀ (i 0))) (P₀ (e₀ (i 1))) (P₀ (e₀ (i 2))) (P₀ (e₀ (i 3))) := by
    funext j; fin_cases j <;> rfl
  change _ = ⟪back P₀ (operator G x) (e₀ (i 0)) (e₀ (i 1)) (e₀ (i 2)),e₀ (i 3)⟫
  rw [he,← hf,back_apply,LinearEquiv.apply_symm_apply,metricRm04_apply]
  exact (eq_inner_riem G x _ _ _ _).trans (G.symm _ _ _)

omit [SigmaCompactSpace M] in
theorem eval_second (a : Row) (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hgeo : IsGeodesic (I := Iₙ) G γ)
    (hV : ∀ i, fixed G γ (V i)) :
    AtSecond (fun s => evaluation G a (γ s) (fun i => V i s))
      (acceleration G a (γ 0) (fun i => V i 0) v₀) := by
  unfold evaluation acceleration
  refine sum_second fun i => scale_second ?_ (a i)
  exact stationary_second (metricRm04 G) hγ hgeo (fun j => V (i j))
    (eventually_all.mpr (fun j => hV (i j)))

theorem Represents.trace [CompactSpace M] [NeZero n] {a : Row} {p : Test}
    (ha : Represents a p) (hf : C.Fits (x := x) P₀) :
    (∑ j, acceleration G a x (fun i => P₀ (e₀ i)) (P₀ (e₀ j))) =
      -p (C.reaction (back P₀ (operator G x))) := by
  unfold acceleration
  rw [Finset.sum_comm,ha,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,← mul_neg]
  congr 1
  have he : (fun j => P₀ (e₀ (i j))) = vec4 (I := Iₙ)
      (P₀ (e₀ (i 0))) (P₀ (e₀ (i 1))) (P₀ (e₀ (i 2))) (P₀ (e₀ (i 3))) := by
    funext j; fin_cases j <;> rfl
  rw [he]
  have h := hf.1.equation C.einstein C.positive hf.curvature (e₀ (i 0)) (e₀ (i 1))
    (e₀ (i 2)) (e₀ (i 3))
  unfold roughLap0SField covDiv0SField at h
  rw [metricTraceFirstTwoField_apply_orthonormal_basis _ _ hf.1.orth] at h
  exact h

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
