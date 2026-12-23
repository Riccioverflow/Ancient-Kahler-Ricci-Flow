import KRFRank.MatchedTrace

/-! # Multiplicity of a largest signed weight and the endpoint kernel -/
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
variable {ι : Type*} [Fintype ι] {b c : ι → ℝ} {ρ : Equiv.Perm ι}

omit [Fintype ι] in
theorem matched_end_sign (ha : a ≠ 0)
    (ht : ∀ i, a*c i ≤ a^2)
    (hm : ∀ i, a*b (ρ i) < a*c i ∧ Real.cos ((b (ρ i)-c i)*(2*Real.pi/|a|)) = 1)
    (j : ι) : a*b j ≤ 0 := by
  obtain ⟨i,rfl⟩ := ρ.surjective j
  linarith only [spectral_drop ha (hm i).1 (hm i).2,ht i]

theorem matched_end_card (ha : a ≠ 0)
    (ht : ∀ i, a*c i ≤ a^2)
    (hm : ∀ i, a*b (ρ i) < a*c i ∧ Real.cos ((b (ρ i)-c i)*(2*Real.pi/|a|)) = 1)
    (hi : (fixedIndex a c).card < (negativeIndex a b).card) :
    (univ.filter (fun j => b j = 0)).card < (univ.filter (fun i => c i = a)).card := by
  classical
  let P := univ.filter (fun i => c i = a)
  let Z := univ.filter (fun j => b j = 0)
  have hz : Disjoint (negativeIndex a b) Z := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    have hh := (mem_filter.mp hj).2.2
    rw [(mem_filter.mp hj').2,mul_zero] at hh
    exact lt_irrefl _ hh
  have hh : ((negativeIndex a b) ∪ Z).card ≤ ((fixedIndex a c) ∪ P).card := by
    apply card_le_card_of_injOn ρ.symm _ (ρ.symm.injective.injOn)
    intro j hj
    obtain ⟨i,rfl⟩ := ρ.surjective j
    rw [Equiv.symm_apply_apply]
    let T := 2*Real.pi/|a|
    have hb : Real.cos (b (ρ i)*T) = 1 := by
      rcases mem_union.mp hj with h|h
      · exact (mem_filter.mp h).2.1
      rw [(mem_filter.mp h).2,zero_mul,Real.cos_zero]
    have hs : Real.sin (b (ρ i)*T) = 0 := by
      have h := Real.sin_sq_add_cos_sq (b (ρ i)*T)
      rw [hb] at h
      nlinarith
    have hc : Real.cos (c i*T) = 1 := by
      have he : Real.cos ((b (ρ i)-c i)*T) = 1 := (hm i).2
      rwa [sub_mul,Real.cos_sub,hb,hs,one_mul,zero_mul,add_zero] at he
    by_cases h : a*c i ≤ 0
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hc,h⟩)
    apply Finset.mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hu := spectral_drop (a := a) (θ := c i) (b := 0) ha
      (by rw [mul_zero]; exact lt_of_not_ge h)
      (by rw [zero_sub,neg_mul,Real.cos_neg]; exact hc)
    rw [sub_zero] at hu
    exact mul_left_cancel₀ ha ((ht i).antisymm hu |>.trans (sq a))
  rw [card_union_of_disjoint hz] at hh
  have h := hh.trans (card_union_le _ _)
  change Z.card < P.card
  omega


end Soliton
end AncientKRF
end
