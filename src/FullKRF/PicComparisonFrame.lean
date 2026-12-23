import FullKRF.PicComparisonField
import FullKRF.SimonsQAlgebra
import FullKRF.PicRicciFrame
import FullKRF.PicComparisonStatic

/-! # Curvature and the Ricci contraction in a Euclidean frame -/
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

def IsFrame (G : SmoothRiemannianMetric Iₙ M) {x : M}
    (P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x) : Prop :=
  ∀ u v, G.inner x (P u) (P v) = ⟪u,v⟫

omit [SigmaCompactSpace M] [T2Space M] in
theorem IsFrame.orth (h : IsFrame G (x := x) P₀) (i j : Fin rnk) :
    G.inner x (((e₀).toBasis.map P₀) i) (((e₀).toBasis.map P₀) j) = if i = j then 1 else 0 :=
  (h _ _).trans (orthonormal_iff_ite.mp (e₀).orthonormal i j)

omit [SigmaCompactSpace M] in
theorem IsFrame.form_eq (h : IsFrame G (x := x) P₀) (a b u v : Eₙ) :
    form (back P₀ (operator G x)) a b u v = paperRm G x (P₀ a) (P₀ b) (P₀ u) (P₀ v) := by
  rw [form,← h,back_apply,LinearEquiv.apply_symm_apply,G.symm x _ (P₀ v),paperRm,eq_inner_riem]
  rfl

omit [SigmaCompactSpace M] in
theorem IsFrame.curv (h : IsFrame G (x := x) P₀) :
    Simons.Curvature soV (back P₀ (operator G x)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b u v
    change ⟪back P₀ (operator G x) a b u,v⟫ = -⟪u,back P₀ (operator G x) a b v⟫
    rw [← h,← h u,back_apply,back_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact skew G x _ _ _ _
  · intro a b
    apply LinearMap.ext
    intro u
    rw [LinearMap.neg_apply,back_apply,back_apply,anti G x (P₀ a),LinearMap.neg_apply,map_neg]
  · intro a b u
    simp only [back_apply,← map_add,cyclic G x,map_zero]
  intro a b u v
  have hh := (Eternal.algebraic G x).pair_swap (P₀ a) (P₀ b) (P₀ u) (P₀ v)
  rw [← h.form_eq,← h.form_eq] at hh
  exact neg_injective hh

omit [SigmaCompactSpace M] in
theorem IsFrame.ricci (h : IsFrame G (x := x) P₀) (he : TwoPlanes.Einstein G c) :
    Simons.ric e₀ (back P₀ (operator G x)) = c • (1 : Module.End ℝ Eₙ) := by
  apply LinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro b
  rw [Simons.ric_apply,sum_inner,LinearMap.smul_apply,one_apply_eq_self,
    real_inner_smul_left,← h a,← he x,← real_trace (E := (e₀).toBasis.map P₀) h.orth]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = paperRm G x (P₀ a) (P₀ (e₀ i)) (P₀ b) (P₀ (e₀ i))
  rw [(Eternal.algebraic G x).anti_last,← h.form_eq,form,neg_neg]

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
