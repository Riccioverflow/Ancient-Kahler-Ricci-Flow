import KRFRank.ReducedFrame
import KRFRank.DriftLinear
import KRFRank.MatchedTrace

/-! # Projection of a critical reduced frame to the returning negative spectrum -/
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "Vγ" => velocity (I := I₁) γ
variable {k : ℝ}

omit [T2Space M] in
theorem ReducedFrame.negative (H : ReducedFrame G f A p b δ x e)
    (hx : gradFun G f x = 0) (hσ : 0 < σ*(f x-b)) (hδ : 0 < δ)
    (c : ι → ℝ) (hc : ‖c‖ = 1) :
    σ * hessFun G f x (combination e c) (combination e c) < 0 := by
  have he := H.bound c hc
  have hn := G.pos x _ (combination_ne_zero H.orth hc)
  rw [reducedMargin,reducedHess,hx,map_zero,zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div,sub_zero] at he
  have hh := lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos hδ hn)) he
  apply neg_of_mul_neg_right _ hσ.le
  rw [show σ * (f x-b) * (σ * hessFun G f x (combination e c) (combination e c)) =
      σ^2 * ((f x-b) * hessFun G f x (combination e c) (combination e c)) by ring]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (left_ne_zero_of_mul hσ.ne')) hh

variable [CompactSpace M]

theorem ReducedFrame.index (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (H : ReducedFrame G f (action hk f (2*Real.pi/|a|)) p b δ x e)
    (hx : gradFun G f x = 0) (hσ : 0 < a*(f x-b)) (hδ : 0 < δ)
    {d : Module.Basis (Fin Rk) ℝ (Tw x)} {r : Fin Rk → ℝ}
    (hd : ∀ i j, G.inner x (d i) (d j) = if i = j then 1 else 0)
    (hr : ∀ i, Weight G x (d i) (r i)) :
    Fintype.card ι ≤ (negativeIndex a r).card := by
  let S := negativeIndex a r
  let P : (ι → ℝ) →ₗ[ℝ] (↥S → ℝ) :=
    LinearMap.pi fun i => (G.inner x (d i)).toLinearMap.comp (columnMap e)
  have hi : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro c hc
    by_contra hn
    let z := ‖c‖⁻¹ • c
    have hz : P z = 0 := by unfold z; rw [map_smul,hc,smul_zero]
    let v := combination e z
    have hv : v ∈ returnSpace (action hk f (2*Real.pi/|a|)) x :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (H.fixed i)
    have hh := H.negative hx hσ hδ z (norm_smul_inv_norm hn)
    rw [hess_weight_sum hs hd hr,Finset.mul_sum] at hh
    apply hh.not_ge
    apply Finset.sum_nonneg
    intro i _
    rw [← mul_assoc]
    by_cases hl : a*r i < 0
    · have hi : G.inner x (d i) v = 0 := by
        by_cases h : Real.cos (r i*(2*Real.pi/|a|)) = 1
        · exact congrFun hz (⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h,hl⟩⟩ : ↥S)
        rw [G.symm]
        exact (hr i).orthogonal_return (hk := hk) hs hx (mem_returnSpace.mp hv) h
      change 0 ≤ a*r i*(G.inner x (d i) v)^2
      rw [hi]
      simp
    exact mul_nonneg (le_of_not_gt hl) (sq_nonneg _)
  simpa only [Module.finrank_pi,Fintype.card_coe,S] using
    LinearMap.finrank_le_finrank_of_injective hi


end Soliton
end AncientKRF
end
