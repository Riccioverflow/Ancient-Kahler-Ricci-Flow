import KRFRank.ForcedPeriod

/-! # Equal middle speeds from two periods joining the minimum and maximum -/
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



theorem TopSlow.saddle_links (D : TopSlow S t) :
    q ∈ fixedComponent (action h.kahler f (2*Real.pi/|a|)) x ∧
      p ∈ fixedComponent (action h.kahler f (2*Real.pi/|b|)) x := by
  constructor
  · obtain ⟨w,hw,hw'⟩ := S.up
    obtain ⟨y,hy,hy',hl,_⟩ := h.strict_gap S.critical hw hw' S.pos.ne'
    have hh := lt_of_mul_lt_mul_left hl S.pos.le
    have he : f y = f q := by
      rcases D.levels y hy' with he|he|he
      · exact (hh.not_ge (he.trans_le S.lower.le)).elim
      · exact (hh.ne' he).elim
      exact he
    unfold fixedComponent
    rw [connectedComponentIn_eq hy]
    exact h.extreme_component (.inr fun z => (H.range z).2.trans_eq he.symm) he.symm _
  obtain ⟨w,hw,hw'⟩ := S.down
  obtain ⟨y,hy,hy',hl,_⟩ := h.strict_gap S.critical hw hw' S.neg.ne
  have hh : f y < f x := lt_of_not_ge fun he => hl.not_ge (mul_le_mul_of_nonpos_left he S.neg.le)
  have he : f y = f p := by
    rcases D.levels y hy' with he|he|he
    · exact he
    · exact (hh.ne he).elim
    exact (hh.not_ge (S.upper.le.trans_eq he.symm)).elim
  unfold fixedComponent
  rw [connectedComponentIn_eq hy]
  exact h.extreme_component (.inl fun z => he.trans_le (H.range z).1) he.symm _

theorem TopSlow.equal_speeds (D : TopSlow S t)
    (ht : ∃ w, G.inner p w w = 1 ∧ Weight G p w t) : a = -b := by
  have h₁ := h.period_forced (r := -r) (t := -t) (b := b) S.critical H.upper
    S.pos.ne' S.neg.ne (neg_ne_zero.mpr H.pos.ne') (neg_ne_zero.mpr D.pos.ne')
    (neg_lt_neg D.below).ne' (mul_lt_mul_of_pos_left S.lower S.pos) S.spectrum
    D.saddle_links.1 (by rw [abs_neg,abs_of_pos H.pos]; exact fixed_flip (action_fixed h.kahler H.lower _) H.same) (by rw [abs_neg,abs_of_pos D.pos]; exact D.same)
    (by rw [S.minus,S.fast_rank_top]) D.unit
  have h₂ := h.period_forced (r := r) (t := t) (b := a) S.critical H.lower S.neg.ne S.pos.ne'
    H.pos.ne' D.pos.ne' D.below.ne (mul_lt_mul_of_neg_left S.upper S.neg)
    (fun w c hv hw => by rcases S.spectrum w c hv hw with he|he|he <;> tauto)
    D.saddle_links.2 (by rw [abs_of_pos H.pos]; exact H.same)
    (by rw [abs_of_pos D.pos]; exact fixed_flip (action_fixed h.kahler H.upper _) D.same)
    (by rw [S.plus,S.fast_rank]) ht
  simpa only [abs_of_pos S.pos,abs_of_neg S.neg] using h₁.antisymm h₂



end Soliton
end AncientKRF
end
