import KRFRank.TightSeparation

/-! # Lower bound for the signed ratio at the saddle detected by the strict moment -/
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
variable {H : FastSlice h p q r}

theorem ThreeSaddle.improved_ratio (S : ThreeSaddle H x a b d 0 e)
    (hd : 0 < d) (he : 0 < e) (hm : n = 2*m) :
    ((n+2:ℝ)+2*(e+1:ℝ))^(d+1) * ((n+2:ℝ)+2*(d+1:ℝ))^(e+1) ≤
      signedRatio G f m (endList (f p) (f q) (d+1) (e+1)) x := by
  have hdim := S.dim
  have hz : Module.finrank ℝ (weightSpace G x 0) = 0 := S.middle
  have ht : m = d+1+(e+1) := by omega
  have hc : coeff G x m = b^(d+1)*a^(e+1) := by
    rw [ht]
    apply h.two_coeff (by omega) S.minus
    intro w c hn hw
    rcases S.spectrum w c hn hw with hl|hl|hl
    · exact .inr hl
    · exact .inl hl
    rw [hl] at hw
    exact (hn (weight_zero_of_rank hz _ hw)).elim
  rw [ratio_of_product hc ht.symm]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (S.left_separation he) _)
    (pow_le_pow_left₀ (by positivity) (S.right_separation hd) _) (by positivity)
    (pow_nonneg (le_trans (by positivity) (S.left_separation he)) _)


end Soliton
end AncientKRF
end
