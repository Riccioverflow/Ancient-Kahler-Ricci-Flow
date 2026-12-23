import KRFRank.SecondRatio

/-! # The only remaining candidate for the two fastest speeds -/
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



theorem TopSlow.triple (D : TopSlow S t) : r = 3*a ∧ t = 2*a := by
  have hr : r = 3*(r-t) := by linarith only [D.ratio]
  suffices r-t = a by constructor <;> linarith only [this,D.ratio]
  apply le_antisymm _ D.bounds.1
  by_contra! hlt
  have hc := S.pos.trans hlt
  have ha : Real.cos (r*(2*Real.pi/(r-t))) = 1 := by
    conv_lhs => arg 1; lhs; rw [hr]
    rw [mul_assoc,mul_div_cancel₀ _ hc.ne']
    simpa using Real.cos_nat_mul_two_pi 3
  have hb := (angle_at_period hc (.inr (abs_of_pos hc))).1
  have hh := h.fixed_pair_bound H.lower S.critical (D.disjoint hlt) H.pos.ne' hc.ne'
    (by linarith only [D.pos]) ha hb
  obtain ⟨w,hw,hw'⟩ := D.complement
  have hpos := weight_rank_pos hw hw'
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler p (r-t)
  rw [S.fast_rank,S.bottom,S.middle] at hh
  have hn := S.dim
  omega

theorem TopSlow.top_bound (D : TopSlow S t) :
    Module.finrank ℝ (weightSpace G q (-t)) ≤ 2*(d+1) := by
  have ht := (angle_at_period (c := -t) D.pos (.inr (by rw [abs_neg,abs_of_pos D.pos]))).1
  have hl := h.fixed_bound H.upper S.critical (neg_ne_zero.mpr D.pos.ne') ht
    (D.excludes S.critical rfl)
  rw [S.top,S.middle] at hl
  have hn := S.dim
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler q (-t)
  omega

theorem TopSlow.top_period (D : TopSlow S t) {w : Tw q} {c : ℝ}
    (hw : G.inner q w w = 1) (hw' : Weight G q w c) :
    Real.cos (c*(2*Real.pi/a)) = 1 := by
  have hmem := fixed_flip (action_fixed h.kahler S.critical _) D.saddle_links.1
  rw [abs_of_pos S.pos] at hmem
  obtain ⟨l,v,hv,hv',hc⟩ :=
    hw'.match_component hw h.positive h.soliton H.upper S.critical hmem
  have hs : Real.cos (l*(2*Real.pi/a)) = 1 := by
    refine (angle_at_period S.pos ?_).1
    rcases S.spectrum _ _ (unit_nonzero hv) hv' with he|he|he
    · exact .inr (by rw [he,abs_of_pos S.pos])
    · exact .inr (by rw [he,abs_of_neg S.neg,D.balance])
    exact .inl he
  rw [show l-c = -(c-l) by ring,neg_mul,Real.cos_neg,cos_turn_diff hs] at hc
  exact hc




end Soliton
end AncientKRF
end
