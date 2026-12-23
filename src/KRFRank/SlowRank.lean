import KRFRank.LowerTurn

/-! # The rank of the second speed at the minimum -/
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

theorem TopSlow.lower_rank (D : TopSlow S t) :
    Module.finrank ℝ (weightSpace G p t) = 2*(e+1) := by
  obtain ⟨v,hv,hv'⟩ := D.unit
  obtain ⟨u,c,hu,hc⟩ := weight_basis h.kahler h.positive q
  obtain ⟨y,hy,hy',hl,hm⟩ := h.index_step H.upper hv hv' (neg_ne_zero.mpr D.pos.ne') hu hc
  rw [abs_neg,abs_of_pos D.pos] at hy
  have he := (D.ends hy' hy).resolve_right (by intro h₀; rw [h₀] at hl; exact lt_irrefl _ hl)
  obtain ⟨w,l,hw,hl'⟩ := weight_basis h.kahler h.positive y
  have hi := (hm w l hw hl').1
  have hsub : Finset.univ.filter (fun i => c i = 0) ⊆ fixedIndex (-t) c := by
    intro i hi'
    apply mem_filter.mpr
    rw [(mem_filter.mp hi').2,zero_mul,mul_zero,Real.cos_zero]
    exact ⟨mem_univ _,rfl,le_rfl⟩
  have hsup : negativeIndex (-t) l ⊆ Finset.univ.filter (fun i => l i = t) := by
    intro i hi'
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi').2
    rw [abs_neg,abs_of_pos D.pos] at h₁
    have hpos : 0 < l i := pos_of_mul_pos_right (by rwa [neg_mul,neg_lt_zero] at h₂) D.pos.le
    exact mem_filter.mpr ⟨mem_univ _,D.lower_turn hy' hy (by simp [hw]) (hl' i) hpos h₁⟩
  have hh := lt_of_le_of_lt (Finset.card_le_card hsub) (hi.trans_le (Finset.card_le_card hsup))
  rw [weight_count hu hc,weight_count hw hl',S.top,
    H.extreme_rank (.inl fun z => (H.range z).1) he] at hh
  have hdis : x ∉ fixedComponent (action h.kahler f (2*Real.pi/t)) p := by
    unfold fixedComponent
    rw [← connectedComponentIn_eq D.same]
    exact D.excludes S.critical rfl
  have hb := h.fixed_bound H.lower S.critical D.pos.ne'
    (angle_at_period D.pos (.inr (abs_of_pos D.pos))).1 hdis
  rw [S.bottom,S.middle] at hb
  have hn := S.dim
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler p t
  omega



end Soliton
end AncientKRF
end
