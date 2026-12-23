import KRFRank.TightRanks
import KRFRank.PowerSum

/-! # Point contributions after multiplying by the simple endpoint weight -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}


open Newton

def scaledTerm (G : SmoothRiemannianMetric I₁ M) (f : M → ℝ) (m : ℕ) (y : M)
    (t : ℝ) (x : M) := t * ((f y - f x)^m / coeff G x (m+1))

omit [NeZero n] [ConnectedSpace M] [CompactSpace M] in
theorem StrictShrinker.scaled_end (h : StrictShrinker G J f)
    (hm : n = 2*(m+1)) (hr : Module.finrank ℝ (weightSpace G x r) = 2*m)
    (hv : v ≠ 0) (hw : Weight G x v t) (hne : t ≠ r) (ht : t ≠ 0) (hp : r ≠ 0)
    (hy : f q - f x = (n+2:ℝ)*r) :
    scaledTerm G f m q t x = (n+2:ℝ)^m := by
  rw [scaledTerm,hy,h.weight_product hm hr hv hw hne,mul_pow]
  field_simp

omit [NeZero n] [ConnectedSpace M] [CompactSpace M] in
theorem StrictShrinker.scaled_le (h : StrictShrinker G J f)
    (hm : n = 2*(m+1)) (ha : Module.finrank ℝ (weightSpace G x a) = 2*m)
    (hv : v ≠ 0) (hw : Weight G x v b) (hne : b ≠ a)
    (ht : (0 < t ∧ b < 0) ∨ (t < 0 ∧ 0 < b))
    (hb : |b| ≤ |t|) (hy : (n+2:ℝ) ≤ (f q - f x) / a) :
    scaledTerm G f m q t x ≤ -(n+2:ℝ)^m := by
  have hn : t / b ≤ -1 := by
    rcases ht with ⟨ht,hb'⟩|⟨ht,hb'⟩
    · rw [abs_of_neg hb',abs_of_pos ht] at hb
      exact (div_le_iff_of_neg hb').mpr (by linarith)
    rw [abs_of_pos hb',abs_of_neg ht] at hb
    exact (div_le_iff₀ hb').mpr (by linarith)
  have hp : (n+2:ℝ)^m ≤ ((f q - f x) / a)^m := pow_le_pow_left₀ (by positivity) hy m
  rw [scaledTerm,h.weight_product hm ha hv hw hne]
  calc
    _ = t / b * ((f q - f x) / a)^m := by rw [div_pow,div_mul_div_comm,mul_div_assoc]
    _ ≤ -1 * ((f q - f x) / a)^m :=
      mul_le_mul_of_nonneg_right hn (le_trans (by positivity) hp)
    _ ≤ _ := by rw [neg_one_mul]; exact neg_le_neg hp


end Soliton
end AncientKRF
end
