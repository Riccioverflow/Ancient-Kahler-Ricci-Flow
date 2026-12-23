import FullKRF.PicTwistPairing

/-! # Invariance of the quadratic reaction in one pair of curvature slots -/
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

local notation "Qₓ" => curvatureQuadraticCombination G (metricRm04 G) x
variable {E : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
    (TangentSpace (𝓡 n) x)}

theorem expanded
    (he : ∀ i l, G.inner x (E i) (E l) = if i = l then 1 else 0) (a b c d : Tx) :
    2 * Qₓ (vec4 a b c d) =
    (∑ i, ∑ j, 𝕋 a b (E i) (E j) * 𝕋 c d (E i) (E j)) +
    2 * ((∑ j, ∑ i, 𝕋 a (E i) c (E j) * 𝕋 b (E i) d (E j)) -
      ∑ j, ∑ i, 𝕋 a (E i) d (E j) * 𝕋 b (E i) c (E j)) := by
  rw [Sectional.polar_combination G x E he,← pair_total (G := G) E, Finset.sum_comm
    (f := fun i j => 𝕋 a (E i) b (E j) * 𝕋 c d (E i) (E j))]
  simp only [← mul_sub,exchange (G := G) c d,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  ring

theorem reaction_invariant (hk : IsKahler G J) (a b c d : Tx) :
    2 * Qₓ (vec4 (𝕁 a) (𝕁 b) c d) = 2 * Qₓ (vec4 a b c d) := by
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  rw [expanded he,expanded he]
  simp only [(hk.identities x).invariant,mixed hk he]

end FixedTwist

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
