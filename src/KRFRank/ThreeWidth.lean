import KRFRank.InteriorRank

/-! # The fastest rank and strict width at a three-level saddle -/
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

theorem ThreeSaddle.fast_rank (S : ThreeSaddle H x a b d z e) :
    Module.finrank ℝ (weightSpace G p r) = 2*(e+1) := by
  have hl := H.interior_rank S.critical S.lower S.upper
  have hu := H.surplus
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler p r
  have hm := S.dim
  have hp := S.bottom
  have hx := S.middle
  have hq := S.top
  omega

theorem ThreeSaddle.jump (S : ThreeSaddle H x a b d z e) :
    f q - f p = (n+2:ℝ)*r := by
  rw [H.trace_gap,S.fast_rank,S.top]
  push_cast
  ring

theorem ThreeSaddle.fast_rank_top (S : ThreeSaddle H x a b d z e) :
    Module.finrank ℝ (weightSpace G q (-r)) = 2*(d+1) := by
  have h₁ := S.jump
  rw [H.trace_gap_top,S.bottom] at h₁
  have he := mul_right_cancel₀ H.pos.ne' h₁
  have hh : (Module.finrank ℝ (weightSpace G q (-r)):ℝ) = 2*(d+1:ℝ) := by
    push_cast at he
    linarith only [he]
  exact_mod_cast hh

theorem ThreeSaddle.strict_width (S : ThreeSaddle H x a b d z e) : a-b < r := by
  have hlt := S.strict.2.2
  rw [S.jump] at hlt
  exact lt_of_mul_lt_mul_left hlt (by positivity)



end Soliton
end AncientKRF
end
