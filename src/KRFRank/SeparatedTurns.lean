import KRFRank.SlowEnds

/-! # The fastest weight does not return at the second period -/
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
variable [ConnectedSpace M]

theorem StrictShrinker.fixed_pair_bound (h : StrictShrinker G J f)
    (hp : gradFun G f p = 0) (hx : gradFun G f x = 0)
    (hdis : x ∉ fixedComponent (action h.kahler f t) p)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (ha' : Real.cos (a*t) = 1) (hb' : Real.cos (b*t) = 1) :
    Module.finrank ℝ (weightSpace G p a) + Module.finrank ℝ (weightSpace G p b) +
      Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G x 0) < n := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive p
  let S := fun r => Finset.univ.filter (fun i => c i = r)
  have hs {r s} (hne : r ≠ s) : Disjoint (S r) (S s) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact hne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2)
  have hd : Disjoint (S a ∪ S b) (S 0) := Finset.disjoint_union_left.mpr ⟨hs ha,hs hb⟩
  have hsub : S a ∪ S b ∪ S 0 ⊆ Finset.univ.filter (fun i => Real.cos (c i*t) = 1) := by
    intro i hi
    simp only [S,Finset.mem_union,mem_filter,Finset.mem_univ,true_and] at hi ⊢
    rcases hi with (hi|hi)|hi
    · rwa [hi]
    · rwa [hi]
    rw [hi,zero_mul,Real.cos_zero]
  have hcard := (Nat.add_le_add_right (Finset.card_le_card hsub) _).trans_lt
    (h.fixed_count hp hx hdis he hc)
  rw [card_union_of_disjoint hd,card_union_of_disjoint (hs hab)] at hcard
  unfold S at hcard
  rwa [weight_count he hc,weight_count he hc,weight_count he hc] at hcard

variable {d z e : ℕ} {H : FastSlice h p q r} {S : ThreeSaddle H x a b d z e}

theorem TopSlow.not_fast (D : TopSlow S t) : Real.cos ((-r)*(2*Real.pi/t)) ≠ 1 := by
  intro hr
  have ht := (angle_at_period (c := -t) D.pos (.inr (by rw [abs_neg,abs_of_pos D.pos]))).1
  have hl := h.fixed_pair_bound H.upper S.critical (D.excludes S.critical rfl)
    (neg_ne_zero.mpr H.pos.ne') (neg_ne_zero.mpr D.pos.ne') (neg_lt_neg D.below).ne hr ht
  obtain ⟨w,hw,hw'⟩ := D.unit
  have h₀ := weight_rank_pos hw hw'
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler q (-t)
  rw [S.fast_rank_top,S.top,S.middle] at hl
  have hn := S.dim
  omega



end Soliton
end AncientKRF
end
