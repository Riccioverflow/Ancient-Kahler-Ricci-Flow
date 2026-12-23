import KRFRank.LargeStep

/-! # Equality in the ordered spectral trace estimate -/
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

theorem matched_trace {ι : Type*} [Fintype ι] {b c : ι → ℝ}
    (ha : a ≠ 0) (ρ : Equiv.Perm ι)
    (hm : ∀ i, a*b (ρ i) < a*c i ∧ Real.cos ((b (ρ i)-c i)*(2*Real.pi/|a|)) = 1) :
    Fintype.card ι * a^2 ≤ a*(∑ i, c i - ∑ j, b j) ∧
    (a*(∑ i, c i - ∑ j, b j) ≤ Fintype.card ι * a^2 → ∀ i, b (ρ i) = c i - a) := by
  have h₁ (i) : a^2 ≤ a*(c i - b (ρ i)) := spectral_drop ha (hm i).1 (hm i).2
  have h₂ : ∑ _i : ι, a^2 = Fintype.card ι * a^2 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
  have h₃ : ∑ i, a*(c i - b (ρ i)) = a*(∑ i, c i - ∑ j, b j) := by
    rw [← mul_sum,sum_sub_distrib,Equiv.sum_comp ρ b]
  rw [← h₂,← h₃]
  refine ⟨sum_le_sum (fun i _ => h₁ i),fun he i => ?_⟩
  have ht : a^2 = a*(c i - b (ρ i)) := by
    by_contra hn
    exact he.not_gt (sum_lt_sum (fun j _ => h₁ j) ⟨i,mem_univ i,lt_of_le_of_ne (h₁ i) hn⟩)
  rw [sq] at ht
  linarith only [mul_left_cancel₀ ha ht]

def fixedIndex {ι : Type*} [Fintype ι] (a : ℝ) (c : ι → ℝ) : Finset ι :=
  univ.filter (fun i => Real.cos (c i*(2*Real.pi/|a|)) = 1 ∧ a*c i ≤ 0)

def negativeIndex {ι : Type*} [Fintype ι] (a : ℝ) (b : ι → ℝ) : Finset ι :=
  univ.filter (fun i => Real.cos (b i*(2*Real.pi/|a|)) = 1 ∧ a*b i < 0)

theorem translated_index {ι : Type*} [Fintype ι] {b c : ι → ℝ}
    (ha : a ≠ 0) (ρ : Equiv.Perm ι) (he : ∀ i, b (ρ i) = c i - a) :
    (negativeIndex a b).card ≤ (fixedIndex a c).card := by
  apply Finset.card_le_card_of_injOn ρ.symm _ (ρ.symm.injective.injOn)
  intro j hj
  obtain ⟨i,rfl⟩ := ρ.surjective j
  obtain ⟨hc,hl⟩ := (mem_filter.mp hj).2
  rw [he] at hc hl
  rw [Equiv.symm_apply_apply]
  have hr := abs_pos.mpr ha
  obtain ⟨h₀,h₁⟩ := angle_at_period (c := a) hr (.inr rfl)
  rw [sub_mul,Real.cos_sub,h₀,h₁,mul_one,mul_zero,add_zero] at hc
  refine mem_filter.mpr ⟨mem_univ _,hc,?_⟩
  have hs := spectral_drop (a := a) (b := (0:ℝ)) (θ := c i) ha
  by_contra! hp
  have hg := hs (by simpa using hp) (by rw [zero_sub,neg_mul,Real.cos_neg]; exact hc)
  linarith only [hg,hl]

end Soliton
end AncientKRF
end
