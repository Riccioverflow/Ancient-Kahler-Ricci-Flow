import KRFRank.TurnClasses

/-! # The largest speed below the fastest forces a jump past the middle level -/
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



open Finset

variable {H : FastSlice h p q r}

theorem ThreeSaddle.top_trace_bound (S : ThreeSaddle H x a b d z e)
    (ht : ∀ w s, w ≠ 0 → Weight G q w (-s) → s < r → s ≤ t) :
    f q ≤ (n:ℝ)/2 + 2*(d+1:ℝ)*r + 2*(z+1:ℝ)*t := by
  obtain ⟨u,c,hu,hc⟩ := weight_basis h.kahler h.positive q
  have hl (i) : -(c i) ≤ t + (if c i = -r then r-t else 0) -
      (if c i = 0 then t else 0) := by
    by_cases hi : c i = -r
    · rw [ite_eq_left hi,ite_eq_right (show c i ≠ 0 by rw [hi]; exact neg_ne_zero.mpr H.pos.ne'),hi]
      linarith
    rw [ite_eq_right hi]
    by_cases he : c i = 0
    · rw [ite_eq_left he,he]; linarith
    rw [ite_eq_right he,add_zero,sub_zero]
    apply ht _ _ (u.ne_zero i) (by rw [neg_neg]; exact hc i)
    have h₁ := (abs_le.mp (H.bound q _ _ (u.ne_zero i) (hc i))).1
    exact neg_lt.mp (lt_of_le_of_ne h₁ (Ne.symm hi))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [sum_neg_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,
    weight_count hu hc,weight_count hu hc,card_univ,Fintype.card_fin,
    S.fast_rank_top,S.top] at hs
  conv_rhs at hs => rw [finrank_euclideanSpace_fin]
  rw [← critical_scalar h.normalized H.upper,weight_trace hu hc]
  conv_lhs => lhs; rw [finrank_euclideanSpace_fin]
  have hn : (n:ℝ) = 2*((d:ℝ)+e+z+2) := by exact_mod_cast S.dim
  push_cast at hs
  linear_combination hs + t * hn

theorem ThreeSaddle.slow_gap (S : ThreeSaddle H x a b d z e)
    (ht : ∀ w s, w ≠ 0 → Weight G q w (-s) → s < r → s ≤ t) :
    f q - f x < (n+2:ℝ)*t := by
  have hn : (n:ℝ) = 2*((d:ℝ)+e+z+2) := by exact_mod_cast S.dim
  have h₁ : (d+1:ℝ)*((n+2:ℝ)*(r+b)) + (e+1:ℝ)*((n+2:ℝ)*a) <
      (d+e+2:ℝ)*(f q-f x) := by
    linear_combination S.excess - (d+1:ℝ)*S.jump
  have h₂ : f q - f x ≤ 2*(d+1:ℝ)*(r+b) + 2*(e+1:ℝ)*a + 2*(z+1:ℝ)*t := by
    linear_combination S.top_trace_bound ht - S.trace
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2*(z+1:ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ n+2 by positivity)
  linear_combination hh + 2*h₁ - (f q - f x)*hn



end Soliton
end AncientKRF
end
