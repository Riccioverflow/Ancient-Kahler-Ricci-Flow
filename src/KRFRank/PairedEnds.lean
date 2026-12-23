import KRFRank.SingleSlow

/-! # The complementary endpoint weights and potential gaps when one side has a single slow speed -/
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

theorem RankFourPoint.paired_ends (S : RankFourPoint H x a b) (hn : 6 ≤ n)
    (hu : SingleSlow G p r ∨ SingleSlow G q (-r)) :
    a-b = r ∧ f x-f p = (n+2:ℝ)*(-b) ∧ f q-f x = (n+2:ℝ)*a ∧
    Module.finrank ℝ (weightSpace G p (-b)) + 2 = n ∧
    Module.finrank ℝ (weightSpace G q (-a)) + 2 = n := by
  obtain ⟨s,hs,hs',hd,he⟩ := S.uniform_of_one hu
  have hz := S.rank
  have hpos : 0 < (n+2:ℝ) := by positivity
  have hlo : s ≤ -b := by
    have hm : x ∈ fixedComponent (action h.kahler f (2*Real.pi/s)) p := by
      by_contra hh
      have hi := h.fixed_bound H.lower S.critical hs.ne' (angle_at_period hs (.inr (abs_of_pos hs))).1 hh
      omega
    obtain ⟨w,c,_,hw,hc,hc',hc'',_⟩ := h.fixed_step hs S.critical
      (fixed_flip (action_fixed h.kahler H.lower _) hm) (σ := -1) (by simpa using S.lower)
    rw [neg_one_mul,neg_pos] at hc'
    have hb : c = b := by
      rcases S.spectrum _ _ (unit_nonzero hw) hc with hh|hh|hh
      · linarith only [hc',S.pos,hh]
      · exact hh
      linarith only [hc',hh]
    rw [abs_of_neg hc',hb] at hc''
    exact hc''
  have hhi : r-s ≤ a := by
    have hp := sub_pos.mpr hs'
    have hm : x ∈ fixedComponent (action h.kahler f (2*Real.pi/(r-s))) q := by
      by_contra hh
      have hi := h.fixed_bound H.upper S.critical (sub_neg.mpr hs').ne
        (angle_at_period hp (.inr (by rw [abs_of_neg (sub_neg.mpr hs'),neg_sub]))).1 hh
      omega
    obtain ⟨w,c,_,hw,hc,hc',hc'',_⟩ := h.fixed_step hp S.critical
      (fixed_flip (action_fixed h.kahler H.upper _) hm) (σ := 1) (by simpa using S.upper)
    rw [one_mul] at hc'
    have ha : c = a := by
      rcases S.spectrum _ _ (unit_nonzero hw) hc with hh|hh|hh
      · exact hh
      · linarith only [hc',S.neg,hh]
      linarith only [hc',hh]
    rw [abs_of_pos hc',ha] at hc''
    exact hc''
  obtain ⟨u,hu₁,hu₂⟩ := unit_of_weight_rank (show 0 < Module.finrank ℝ (weightSpace G x a)
    by rw [S.plus]; decide)
  obtain ⟨v,hv₁,hv₂⟩ := unit_of_weight_rank (show 0 < Module.finrank ℝ (weightSpace G x b)
    by rw [S.minus]; decide)
  have h₁ := (H.sharp_bounds S.critical hu₁ hu₂).2
  have h₂ := (H.sharp_bounds S.critical hv₁ hv₂).1
  have hg := (H.simple_fast S.critical S.lower S.upper S.rank).2.2.2.2
  have hw : a-b ≤ r := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [h₁,h₂,hg]
  have hl : -b = s := by linarith only [hw,hlo,hhi]
  have hh : -a = s-r := by linarith only [hw,hlo,hhi]
  have heq : a-b = r := by linarith only [hl,hh]
  rw [← heq] at hg
  exact ⟨heq,by linarith only [h₁,h₂,hg],by linarith only [h₁,h₂,hg],by rwa [hl],by rwa [hh]⟩


end Soliton
end AncientKRF
end
