import KRFRank.RankFourPoint

/-! # Nonresonant weights at a rank-four critical point determine both endpoint spectra -/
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


variable {H : FastSlice h p q r}

theorem RankFourPoint.separate (S : RankFourPoint H x a b) (hn : 6 ≤ n)
    (hl : Real.cos (a*(2*Real.pi/|b|)) ≠ 1)
    (hu : Real.cos (b*(2*Real.pi/|a|)) ≠ 1) :
    a-b = r ∧ f x-f p = (n+2:ℝ)*(-b) ∧ f q-f x = (n+2:ℝ)*a ∧
    Module.finrank ℝ (weightSpace G p (-b)) + 2 = n ∧
    Module.finrank ℝ (weightSpace G q (-a)) + 2 = n := by
  obtain ⟨s,hs,hs',h₁,h₂,hd,he⟩ := H.uniform_slow S.critical S.lower S.upper S.rank
    (fun w c hv hw hc hc' => (S.lower_cap hl w c hv hw hc hc').2)
    (fun w c hv hw hc hc' => (S.upper_cap hu w c hv hw hc hc').2)
  have hz := S.rank
  have hpos : 0 < (n+2:ℝ) := by positivity
  have hlo : -b = s := by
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
    apply le_antisymm _ hc''
    apply le_of_mul_le_mul_left _ hpos
    rw [hb] at hc
    linarith only [h₁,(H.sharp_bounds S.critical hw hc).1]
  have hhi : a = r-s := by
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
    apply le_antisymm _ hc''
    apply le_of_mul_le_mul_left _ hpos
    rw [ha] at hc
    linarith only [h₂,(H.sharp_bounds S.critical hw hc).2]
  exact ⟨by linarith only [hlo,hhi],by rwa [hlo],by rwa [hhi],by rwa [hlo],
    by rwa [hhi,neg_sub]⟩


end Soliton
end AncientKRF
end
