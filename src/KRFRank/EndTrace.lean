import KRFRank.EndMultiplicity

/-! # Improvement of the matched trace by the excess multiplicity -/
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


open Finset

theorem matched_trace_bound {ι : Type*} [Fintype ι] {b c : ι → ℝ} {ρ : Equiv.Perm ι}
    (ha : a ≠ 0)
    (hm : ∀ i, a*b (ρ i) < a*c i ∧ Real.cos ((b (ρ i)-c i)*(2*Real.pi/|a|)) = 1) :
    ((Fintype.card ι : ℝ) + (univ.filter (fun i => c i = a)).card -
      (univ.filter (fun j => b j = 0)).card) * a^2 ≤ a*(∑ i, c i - ∑ j, b j) := by
  have h₁ (i) : a^2 + (if c i = a then a^2 else 0) - (if b (ρ i) = 0 then a^2 else 0)
      ≤ a*(c i - b (ρ i)) := by
    have ht := spectral_drop ha (hm i).1 (hm i).2
    by_cases he : c i = a
    · rw [ite_eq_left he,he]
      rw [he] at ht
      by_cases hz : b (ρ i) = 0
      · rw [ite_eq_left hz]; linarith only [ht]
      rw [ite_eq_right hz]
      have hs : a*b (ρ i) < 0 := lt_of_le_of_ne (by linarith only [ht]) (mul_ne_zero ha hz)
      have hc := (hm i).2
      rw [he,sub_mul,Real.cos_sub] at hc
      obtain ⟨h₀,h₁⟩ := angle_at_period (c := a) (abs_pos.mpr ha) (.inr rfl)
      rw [h₀,h₁,mul_one,mul_zero,add_zero] at hc
      have hd := spectral_drop (a := a) (θ := 0) (b := b (ρ i)) ha
        (by rw [mul_zero]; exact hs) (by rwa [sub_zero])
      linarith only [hd]
    rw [ite_eq_right he,add_zero]
    exact (sub_le_self _ (by split <;> positivity)).trans ht
  have hh := Finset.sum_le_sum (s := univ) fun i _ => h₁ i
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp ρ (fun j => if b j = 0 then a^2 else 0),
    ← sum_filter,← sum_filter,← mul_sum,sum_sub_distrib,Equiv.sum_comp ρ b] at hh
  simp only [sum_const,card_univ,nsmul_eq_mul] at hh
  linarith only [hh]


end Soliton
end AncientKRF
end
