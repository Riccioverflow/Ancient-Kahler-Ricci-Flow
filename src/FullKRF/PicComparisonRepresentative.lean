import FullKRF.PicComparisonFrame
import FullKRF.PicComparisonFixes
import FullKRF.SimonsQUnit

/-! # The parallel representative has the Einstein constant of the original curvature -/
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

omit [SigmaCompactSpace M] [T2Space M] in
theorem IsFrame.move (h : IsFrame G (x := x) P₀) (hp : ParallelNull G)
    (ha : Transport G (p := x) (q := y) A) : IsFrame G (x := y) (P₀.trans A) :=
  fun a b => ((ha.preserves hp).metric _ _).trans (h a b)

omit [SigmaCompactSpace M] in
theorem IsFrame.representative (h : IsFrame G (x := x) P₀) (hp : ParallelNull G)
    (he : TwoPlanes.Einstein G c) (hm : operator G x - D x ∈ Einstein.directions (orbitAt G x)) :
    Simons.Curvature soV (back P₀ (D x)) ∧
      Simons.ric e₀ (back P₀ (D x)) = c • (1 : Module.End ℝ Eₙ) := by
  constructor
  · change back P₀ (D x) ∈ tensors soV
    apply back_span P₀ (mem_span hm)
    rintro _ ⟨y,A,hA,rfl⟩
    exact (h.move hp hA).curv
  let L := (ricMap e₀).comp (back P₀).toLinearMap
  have hL : ∀ T ∈ orbitAt G x, L T = c • (1 : Module.End ℝ Eₙ) := by
    rintro _ ⟨y,A,hA,rfl⟩
    exact (h.move hp hA).ricci he
  have hu := Einstein.constant L hL hm
  rw [map_sub,hL _ (mem_orbit G x),sub_eq_zero] at hu
  exact hu.symm

variable [CompactSpace M] [NeZero n]

theorem Coherent.frame_fixes (hd : Coherent G D) (hp : ParallelNull G)
    (P : Eₙ ≃ₗ[ℝ] Tx) (a b : Eₙ) :
    Fixes (back P (D x)) (back P (operator G x) a b) :=
  back_fixes (hd.fixed hp x (P a) (P b)) P

theorem Coherent.frame_invariant (hd : Coherent G D) (hp : ParallelNull G)
    (hm : operator G x - D x ∈ Einstein.directions (orbitAt G x))
    (P : Eₙ ≃ₗ[ℝ] Tx) : Invariant (back P (D x)) := by
  intro a b
  exact back_fixes (hd.invariant hp hm (P a) (P b)) P

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
