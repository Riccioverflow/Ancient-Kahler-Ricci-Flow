import KRFRank.TerminalGap

/-! # A signed trace estimate from the least nonzero speed at an endpoint -/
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
omit [CompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem StrictShrinker.terminal_trace (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (ht : t ≠ 0)
    (hs : ∀ w c, w ≠ 0 → Weight G x w c → c ≠ 0 → a ≤ σ*c) :
    (Module.finrank ℝ (weightSpace G x t):ℝ) * (σ*t - a) +
      ((n:ℝ) - Module.finrank ℝ (weightSpace G x 0)) * a ≤ σ * ((n:ℝ)/2 - f x) := by
  obtain ⟨u,k,hu,hk⟩ := weight_basis h.kahler h.positive x
  have hl (i) : (if k i = t then σ*t-a else 0) + a - (if k i = 0 then a else 0) ≤ σ*k i := by
    by_cases hi : k i = t
    · rw [hi,ite_eq_left rfl,ite_eq_right ht]
      linarith
    rw [ite_eq_right hi]
    by_cases he : k i = 0
    · rw [he,ite_eq_left rfl]
      simp
    rw [ite_eq_right he,zero_add,sub_zero]
    exact hs _ _ (u.ne_zero i) (hk i) he
  have heq : (Rk:ℝ) = n := by exact_mod_cast (show Rk = n from finrank_euclideanSpace_fin)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin,weight_count hu hk,
    weight_count hu hk,← Finset.mul_sum,heq] at hh
  rw [← critical_scalar h.normalized hx,weight_trace hu hk,heq]
  linarith only [hh]


end Soliton
end AncientKRF
end
