import FullKRF.AxisGap
import FullKRF.PicTwist

/-! # Separation of two distinct choices in an orthonormal frame -/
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

omit [SigmaCompactSpace M] [T2Space M]

theorem Twist.eq_of_close (hp : Twist G (x := x) P) (_hq : Twist G (x := x) Q)
    (hc : 3 ≤ n ∧ (Q = P ∨ Q = -P))
    {f : Fin rnk → Tx} (hf : ∀ i j, G.inner x (f i) (f j) = if i = j then 1 else 0)
    (he : ∑ i : Fin rnk, ∑ j : Fin rnk, |G.inner x (P (f i)) (f j) - G.inner x (Q (f i)) (f j)| < 1) :
    P = Q := by
  obtain ⟨hd,hq|hq⟩ := hc
  · exact hq.symm
  subst Q
  simp only [neg_apply,map_neg] at he
  let k : Fin rnk := ⟨0,by rw [finrank_euclideanSpace_fin]; omega⟩
  refine False.elim (he.not_ge (ComplexStructure.separation
    (fun i j => G.inner x (P (f i)) (f j)) k ?_))
  have hm := action_components (x := x) P (f := f) hf (P (f k)) (f k)
  rw [hp.square] at hm
  simpa [hf,G.symm x _ (P (f k)),Finset.mul_sum] using hm.symm

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
