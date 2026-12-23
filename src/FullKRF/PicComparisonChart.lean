import FullKRF.PicComparisonOrthonormal
import FullKRF.PicMovingFrame
import FullKRF.PicRange

/-! # Local parametrization by a compact set of Euclidean frames -/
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

omit [SigmaCompactSpace M] [T2Space M]

variable (n) in
def unitFrames : Set Frames :=
  {v | ∀ i j, ⟪v i,v j⟫ = if i = j then 1 else 0}

variable (n) in
theorem compact_unitFrames : IsCompact (unitFrames n) := by
  have hc : IsClosed (unitFrames n) := by
    simp only [unitFrames,ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    exact isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  apply (isCompact_closedBall (0 : Frames) 1).of_isClosed_subset hc
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hh := hv i i
  rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hh
  nlinarith

def extendFrame (X : Idx → SmoothField Iₙ M) (q : M) (a : Eₙ) : TangentSpace Iₙ q :=
  ∑ i, ⟪e₀ i,a⟫ • X i q

theorem extendFrame_eq (hx : ∀ i, P₀ (e₀ i) = X i x) (a : Eₙ) :
    extendFrame X x a = P₀ a := by
  simpa only [extendFrame,map_sum,map_smul,hx] using congrArg P₀ ((e₀).sum_repr' a)

omit [TopologicalSpace Y] in
theorem parametrization (h : ∀ i j, G.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (f : (Idx → Tx) → Y) :
    {z | ∃ P : Eₙ ≃ₗ[ℝ] Tx, IsFrame G (x := x) P ∧ z = f (fun i => P (e₀ i))} =
    (fun v : Frames => f (fun i => extendFrame X x (v i))) '' unitFrames n := by
  obtain ⟨B,hB,hb⟩ := frame_of_vectors (G := G) (x := x) _ h
  ext z
  constructor
  · rintro ⟨P,hP,rfl⟩
    refine ⟨fun i => B.symm (P (e₀ i)),?_,?_⟩
    · intro i j
      rw [← hB,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
      exact hP.orth _ _
    simp only [extendFrame_eq (x := x) (X := X) (P₀ := B) hb,LinearEquiv.apply_symm_apply]
  rintro ⟨v,hv,rfl⟩
  obtain ⟨P,hP,hp⟩ := frame_of_vectors (G := G) (x := x) (fun i => B (v i))
    (fun i j => (hB _ _).trans (hv i j))
  refine ⟨P,hP,?_⟩
  simp only [extendFrame_eq (x := x) (X := X) (P₀ := B) hb,hp]

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
