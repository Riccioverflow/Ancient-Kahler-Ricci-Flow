import FullKRF.PicNullLie
import KRFRank.DerivativePaper

/-! # Covariant derivatives of the curvature tensor as skew operators -/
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

open CurvatureTrace
omit [SigmaCompactSpace M]
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
local notation "Rₓ" => CurvatureTrace.operator G x
variable {A B : Module.End ℝ (TangentSpace (𝓡 n) x)}
namespace Jacobi

theorem represent_derivative (G : SmoothRiemannianMetric Iₙ M) (y a b : Tx) :
    ∃ A : Endₓ, ∀ z w, G.inner x (A z) w = dRm G x y a b z w := by
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  let B : Endₓ :=
    { toFun := fun z => ∑ i, dRm G x y z (E i) a b • E i
      map_add' := by
        intro z w
        simp only [dRm_add,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro r z
        simp only [dRm_smul,mul_smul,Finset.smul_sum,RingHom.id_apply] }
  refine ⟨B,fun z w => ?_⟩
  let l : Tx →ₗ[ℝ] ℝ :=
    { toFun := fun v => dRm G x y v z a b
      map_add' := fun _ _ => dRm_add _ _ _ _ _ _ _ _
      map_smul' := fun _ _ => dRm_smul _ _ _ _ _ _ _ _ }
  have hh := congrArg l (orth_coordinates E he w)
  simp only [map_sum,map_smul,smul_eq_mul] at hh
  change (∑ i, G.inner x (E i) w * dRm G x y (E i) z a b) = dRm G x y w z a b at hh
  rw [dRm_pair G x y a b,dRm_skew G x y z w,← hh]
  change G.inner x (∑ i, dRm G x y z (E i) a b • E i) w = _
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dRm_skew G x y z]
  ring

def derivativeOp (G : SmoothRiemannianMetric Iₙ M) (y a b : Tx) : Endₓ :=
  (represent_derivative G y a b).choose

theorem derivative_eval (G : SmoothRiemannianMetric Iₙ M) (y a b z w : Tx) :
    G.inner x (derivativeOp G y a b z) w = dRm G x y a b z w :=
  (represent_derivative G y a b).choose_spec z w

theorem derivative_skew (G : SmoothRiemannianMetric Iₙ M) (y a b : Tx) :
    Skew (G.inner x).toBilinForm (derivativeOp G y a b) := by
  intro z w
  change G.inner x (derivativeOp G y a b z) w = -G.inner x z (derivativeOp G y a b w)
  rw [G.symm x z,derivative_eval,derivative_eval,dRm_pair,dRm_pair G x y a b w,dRm_skew]

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
