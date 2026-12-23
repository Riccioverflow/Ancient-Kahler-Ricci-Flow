import KRFRank.ThreeSaddle

/-! # A strict increase above the minimum jump towards the top -/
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



variable {H : FastSlice h p q r}

omit [NeZero n] [ConnectedSpace M] in
theorem ThreeSaddle.excess (S : ThreeSaddle H x a b d z e) :
    (d+1:ℝ)*(f x - f p + (n+2:ℝ)*b) < (e+1:ℝ)*(f q - f x - (n+2:ℝ)*a) := by
  have hn : (n:ℝ) = 2*((d:ℝ)+e+z+2) := by exact_mod_cast S.dim
  linear_combination S.moment + ((n:ℝ)/2+1)*S.trace - f x/2 * hn

theorem ThreeSaddle.strict (S : ThreeSaddle H x a b d z e) :
    f p ≤ f x + (n+2:ℝ)*b ∧ f x + (n+2:ℝ)*a < f q ∧ (n+2:ℝ)*(a-b) < f q - f p := by
  obtain ⟨w,hw,hw'⟩ := S.down
  have hp := (H.sharp_bounds S.critical hw hw').1
  have hp' : 0 ≤ f x - f p + (n+2:ℝ)*b := by linarith only [hp]
  have hq := (mul_nonneg (show (0:ℝ) ≤ d+1 by positivity) hp').trans_lt S.excess
  have hq' := pos_of_mul_pos_right hq (show (0:ℝ) ≤ e+1 by positivity)
  exact ⟨hp,by linarith only [hq'],by linarith only [hp,hq']⟩



end Soliton
end AncientKRF
end
