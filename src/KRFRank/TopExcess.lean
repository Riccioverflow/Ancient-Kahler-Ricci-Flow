import KRFRank.TripleSpeed

/-! # Upper bound for the jump above the middle value -/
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

variable {H : FastSlice h p q r} {S : ThreeSaddle H x a b d z e}



open Finset

theorem TopSlow.top_excess (D : TopSlow S t) :
    f q - f x - (n+2:ℝ)*a ≤ 4*(d+1:ℝ)*a := by
  obtain ⟨u,c,hu,hc⟩ := weight_basis h.kahler h.positive q
  have ht : -t ≠ 0 := neg_ne_zero.mpr D.pos.ne'
  have hr : -r ≠ 0 := neg_ne_zero.mpr H.pos.ne'
  have hrt : -r ≠ -t := (neg_lt_neg D.below).ne
  have hl (i) : -c i ≤ a + (if c i = -r then 2*a else 0) + (if c i = -t then a else 0) -
      (if c i = 0 then a else 0) := by
    by_cases h₁ : c i = -r
    · rw [h₁,ite_eq_left rfl,ite_eq_right hrt,ite_eq_right hr]; linarith only [D.triple.1]
    rw [ite_eq_right h₁]
    by_cases h₂ : c i = -t
    · rw [h₂,ite_eq_left rfl,ite_eq_right ht]; linarith only [D.triple.2]
    rw [ite_eq_right h₂]
    by_cases h₃ : c i = 0
    · rw [h₃,ite_eq_left rfl]; linarith
    rw [ite_eq_right h₃,add_zero,add_zero,sub_zero]
    have h₀ : G.inner q (u i) (u i) = 1 := by simp [hu]
    have hp := ((hc i).endpoint_signs h₀ h.soliton h.kahler H.upper).2 (fun y => (H.range y).2)
    have hb := (abs_le.mp (H.bound _ _ _ (u.ne_zero i) (hc i))).1
    have hh := D.greatest _ (-c i) (u.ne_zero i) (by rw [neg_neg]; exact hc i)
      (neg_lt.mp (lt_of_le_of_ne hb (Ne.symm h₁)))
    have hh' : |c i| < 2*a := by
      rw [abs_of_nonpos hp,← D.triple.2]
      exact lt_of_le_of_ne hh (by intro he; apply h₂; linarith only [he])
    rcases small_turn S.pos hh' (D.top_period h₀ (hc i)) with he|he
    · exact (h₃ he).elim
    rw [abs_of_nonpos hp] at he
    exact he.le
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [sum_neg_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
    ← sum_filter,← sum_filter,sum_const,sum_const,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,weight_count hu hc,weight_count hu hc,
    weight_count hu hc,card_univ,Fintype.card_fin,S.fast_rank_top,S.top] at hs
  conv_rhs at hs => rw [finrank_euclideanSpace_fin]
  rw [← critical_scalar h.normalized H.upper,weight_trace hu hc,S.trace]
  conv_lhs => lhs; lhs; lhs; rw [finrank_euclideanSpace_fin]
  have hb : b = -a := by linarith only [D.balance]
  rw [hb]
  push_cast at hs
  have hk : (Module.finrank ℝ (weightSpace G q (-t)):ℝ) ≤ 2*(d+1:ℝ) := by
    exact_mod_cast D.top_bound
  linarith only [hs,mul_le_mul_of_nonneg_right hk S.pos.le]



end Soliton
end AncientKRF
end
