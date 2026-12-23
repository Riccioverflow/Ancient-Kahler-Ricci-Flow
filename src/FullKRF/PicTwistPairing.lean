import FullKRF.PicRowAgree
import FullKRF.PicGeometry

/-! # A contraction identity for the Ricci flow reaction at a Kähler slice -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.TensorField.Coordinates
open ComplexStructure
namespace FixedTwist
local notation "𝕁" => J x
local notation "𝕋" => paperRm G x

omit [SigmaCompactSpace M]
variable {E : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
    (TangentSpace (𝓡 n) x)}

omit [T2Space M] in
theorem inner_rotated (hk : IsKahler G J)
    (he : ∀ i l, G.inner x (E i) (E l) = if i = l then 1 else 0) (a b : Tx) :
    ∑ i, G.inner x (𝕁 (E i)) a * G.inner x (𝕁 (E i)) b =
    ∑ i, G.inner x (E i) a * G.inner x (E i) b := by
  have hs (z w : Tx) : ∑ i, G.inner x (E i) z * G.inner x (E i) w = G.inner x z w := by
    conv_rhs => rw [← orth_coordinates E he z]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
  have hj (z w : Tx) : G.inner x (𝕁 z) w = -G.inner x z (𝕁 w) := by
    rw [← hk.orthogonal x z (𝕁 w),hk.square,map_neg,neg_neg]
  simp only [hj,neg_mul_neg,hs,hk.square,map_neg,neg_neg]

theorem mixed (hk : IsKahler G J)
    (he : ∀ i l, G.inner x (E i) (E l) = if i = l then 1 else 0) (a b c d q : Tx) :
    ∑ i, 𝕋 (𝕁 a) (E i) c q * 𝕋 (𝕁 b) (E i) d q =
    ∑ i, 𝕋 a (E i) c q * 𝕋 b (E i) d q := by
  have h := hk.identities x
  have heq (p y z w : Tx) : 𝕋 y p z w = -G.inner x p (operator G x z w y) := by
    rw [h.pair,paperRm,eq_inner_riem]
    rfl
  simp only [h.moveJ a,h.moveJ b,neg_mul_neg,heq]
  exact inner_rotated hk he _ _

theorem exchange (a b p q : Tx) :
    𝕋 a p b q - 𝕋 b p a q = 𝕋 a b p q := by
  have h := Eternal.algebraic G x
  have hh := h.bianchi a b p q
  rw [h.anti_first p a] at hh
  linarith only [hh]

theorem pair_total (E : Fin d → Tx) (a b c f : Tx) :
    2 * (∑ i, ∑ j, 𝕋 a (E i) b (E j) * 𝕋 c f (E i) (E j)) =
      ∑ i, ∑ j, 𝕋 a b (E i) (E j) * 𝕋 c f (E i) (E j) := by
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := Eternal.algebraic G x
  rw [h.pair_swap a (E j),h.anti_last c f (E j),← exchange (G := G) a b]
  ring

end FixedTwist

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
