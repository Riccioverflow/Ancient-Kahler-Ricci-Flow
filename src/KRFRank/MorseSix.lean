import KRFRank.ThirdTail

/-! # All critical points are nondegenerate for a nonconstant strict shrinker in complex dimension three -/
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
open Newton
variable {c d k l s : ℝ}
variable {P Q z : M} {L B : ℝ}
variable [SigmaCompactSpace M] {S : Finset M}
variable {E : SixEnds H P Q x σ t L B} {U V : ℝ} {w : M}

theorem SixEnds.impossible (E : SixEnds H P Q x σ t L B) : False := by
  obtain ⟨_,_,Y⟩ := E.second_saddle
  obtain ⟨_,_,Z⟩ := E.reverse.second_saddle
  obtain ⟨_,_,Z'⟩ := E.reverse.reverse.second_saddle
  have hv := Z.complement Z'
  rw [show r-(r-L) = L by ring] at hv
  exact Y.not_both Z (Y.complement Z) hv

theorem RankFourPoint.not_six (D : RankFourPoint H x a b) (hn : n = 6) : False := by
  obtain ⟨_,_,E⟩ := D.six_ends hn
  exact E.impossible

theorem FastSlice.nondegenerate_six (H : FastSlice h p q r) (hn : n = 6)
    (hx : gradFun G f x = 0) : Module.finrank ℝ (weightSpace G x 0) = 0 := by
  rcases H.nullity_at_six hn hx with h₀|⟨h₀,hp,hq⟩
  · exact h₀
  obtain ⟨_,_,D⟩ := H.rank_four_point hx hp hq (by omega)
  exact (D.not_six hn).elim

theorem StrictShrinker.nondegenerate_six (h : StrictShrinker G J f) (hn : n = 6)
    (hf : ∃ p q, f p ≠ f q) (hx : gradFun G f x = 0) :
    Module.finrank ℝ (weightSpace G x 0) = 0 := by
  obtain ⟨_,_,_,H⟩ := h.fast_slice hf
  exact H.nondegenerate_six hn hx

theorem StrictShrinker.isolated_six (h : StrictShrinker G J f) (hn : n = 6)
    (hf : ∃ p q, f p ≠ f q) (hx : gradFun G f x = 0) :
    isolated G f x := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  exact ⟨hx,(isolated_iff_kernel hc h.kahler h.soliton hx).mpr
    (weight_zero_of_rank (h.nondegenerate_six hn hf hx))⟩

theorem StrictShrinker.finite_six (h : StrictShrinker G J f)
    (hn : n = 6) (hf : ∃ p q, f p ≠ f q) :
    {x | gradFun G f x = 0}.Finite := by
  exact h.finite_nondegenerate.subset fun x hx => ⟨hx,h.nondegenerate_six hn hf hx⟩


end Soliton
end AncientKRF
end
