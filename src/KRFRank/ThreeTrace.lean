import KRFRank.ThreeSharp

/-! # The full spectrum and potential at a point of equality in the rank bound -/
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

omit [CompactSpace M] [NeZero n] in
theorem three_spectrum (h : StrictShrinker G J f) (ha : 0 < a) (hb : b < 0)
    (ht : Module.finrank ℝ (weightSpace G x a) + Module.finrank ℝ (weightSpace G x b) +
      Module.finrank ℝ (weightSpace G x 0) = n) :
    ∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ c = b ∨ c = 0 := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  let S := fun r => univ.filter (fun i => c i = r)
  have hs {r t} (hne : r ≠ t) : Disjoint (S r) (S t) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2)
  have hd : Disjoint (S a ∪ S b) (S 0) :=
    Finset.disjoint_union_left.mpr ⟨hs ha.ne',hs hb.ne⟩
  have hall : S a ∪ S b ∪ S 0 = Finset.univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint hd,card_union_of_disjoint (hs (hb.trans ha).ne'),Fintype.card_fin]
    unfold S
    rw [weight_count he hc,weight_count he hc,weight_count he hc,finrank_euclideanSpace_fin,ht]
  intro w r hw hr
  obtain ⟨i,rfl⟩ := hr.in_basis hw he hc
  have hi : i ∈ S a ∪ S b ∪ S 0 := hall.symm ▸ mem_univ _
  simpa only [S,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,or_assoc] using hi

omit [CompactSpace M] [NeZero n] in
theorem three_trace (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (ha : 0 < a) (hb : b < 0)
    (hs : ∀ w c, w ≠ 0 → Weight G x w c → c = a ∨ c = b ∨ c = 0) :
    f x = (n:ℝ)/2 - (Module.finrank ℝ (weightSpace G x a)*a +
      Module.finrank ℝ (weightSpace G x b)*b) := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  have hu (i) : c i = (if c i = a then a else 0) + (if c i = b then b else 0) := by
    rcases hs _ _ (e.ne_zero i) (hc i) with h₁|h₁|h₁
    · simp only [h₁,ite_true,ite_eq_right (hb.trans ha).ne',add_zero]
    · simp only [h₁,ite_true,ite_eq_right (hb.trans ha).ne,zero_add]
    rw [h₁,ite_eq_right ha.ne,ite_eq_right hb.ne',add_zero]
  rw [← critical_scalar h.normalized hx,weight_trace he hc,
    Finset.sum_congr (s₁ := univ) rfl (fun i _ => hu i),sum_add_distrib,
    ← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    weight_count he hc,weight_count he hc,finrank_euclideanSpace_fin]


end Soliton
end AncientKRF
end
