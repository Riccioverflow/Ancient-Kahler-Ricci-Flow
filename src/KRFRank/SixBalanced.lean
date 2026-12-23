import KRFRank.PeriodGap
import KRFRank.WeightProduct

/-! # Critical values and signed determinants for two opposite speeds in complex dimension three -/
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

variable {H : FastSlice h p q r} {y : M}

open Newton Finset

omit [ConnectedSpace M] [CompactSpace M] [NeZero n] in
theorem StrictShrinker.balanced_six (h : StrictShrinker G J f)
    (hn : n = 6) (hx : gradFun G f x = 0) (ht : 0 < t)
    (hz : Module.finrank ℝ (weightSpace G x 0) = 0)
    (ha : 2 ≤ Module.finrank ℝ (weightSpace G x t))
    (hb : 2 ≤ Module.finrank ℝ (weightSpace G x (-t)))
    (hs : ∀ w c, w ≠ 0 → Weight G x w c → c = t ∨ c = -t ∨ c = 0) :
    (f x = 3 - 2*t ∧ coeff G x 3 = -t^3) ∨ (f x = 3 + 2*t ∧ coeff G x 3 = t^3) := by
  have hne : -t ≠ t := by linarith only [ht]
  obtain ⟨u,c,hu,hc⟩ := weight_basis h.kahler h.positive x
  let A := univ.filter (fun i => c i = t)
  let B := univ.filter (fun i => c i = -t)
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact hne ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hi).2)
  have he : A ∪ B = Finset.univ := by
    ext i
    simp only [A,B,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
    rcases hs _ _ (u.ne_zero i) (hc i) with e|e|e
    · exact .inl e
    · exact .inr e
    have hw := hc i
    rw [e] at hw
    exact (u.ne_zero i (weight_zero_of_rank hz _ hw)).elim
  have hr := congrArg Finset.card he
  rw [card_union_of_disjoint hd,card_univ,Fintype.card_fin] at hr
  unfold A B at hr
  rw [weight_count hu hc,weight_count hu hc,finrank_euclideanSpace_fin] at hr
  obtain ⟨i,hi⟩ := even_weightSpace h.kahler x t
  have hf := three_trace h hx ht (neg_neg_of_pos ht) hs
  have hn' : (n:ℝ) = 6 := by exact_mod_cast hn
  rw [hn'] at hf
  by_cases he' : Module.finrank ℝ (weightSpace G x t) = 4
  · left
    obtain ⟨v,hv,hw⟩ := unit_of_weight_rank
      (by omega : 0 < Module.finrank ℝ (weightSpace G x (-t)))
    constructor
    · rw [he',show Module.finrank ℝ (weightSpace G x (-t)) = 2 by omega] at hf
      push_cast at hf
      linarith only [hf]
    rw [show 3 = (2:ℕ)+1 by decide,h.weight_product (m := 2) hn he' (unit_nonzero hv) hw hne]
    ring
  right
  have h₀ : Module.finrank ℝ (weightSpace G x (-t)) = 4 := by omega
  obtain ⟨v,hv,hw⟩ := unit_of_weight_rank
    (by omega : 0 < Module.finrank ℝ (weightSpace G x t))
  constructor
  · rw [h₀,show Module.finrank ℝ (weightSpace G x t) = 2 by omega] at hf
    push_cast at hf
    linarith only [hf]
  rw [show 3 = (2:ℕ)+1 by decide,h.weight_product (m := 2) hn h₀ (unit_nonzero hv) hw (Ne.symm hne)]
  ring


end Soliton
end AncientKRF
end
