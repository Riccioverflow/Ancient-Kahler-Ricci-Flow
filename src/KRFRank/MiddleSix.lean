import KRFRank.EqualSix

/-! # The unique possible exceptional level and normalization of its weights -/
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
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {h : StrictShrinker G J f} {L : List ℝ} {S : Finset M}
variable {x y : M} {a b t : ℝ} {H : FastSlice h p q r}

theorem RankFourPoint.middle_six (D : RankFourPoint H x a b) (hn : n = 6) :
    f x = 3 ∧ CriticalPeriod G f a ∧ b = -a ∧ ¬ SingleSlow G p r ∧ ¬ SingleSlow G q (-r) := by
  have hb : b = -a := by rw [D.equal_six hn,neg_neg]
  refine ⟨?_,?_,hb,fun hu => D.no_single_six hn (.inl hu),fun hu => D.no_single_six hn (.inr hu)⟩
  · have hn' : (n:ℝ) = 6 := by exact_mod_cast hn
    rw [three_trace h D.critical D.pos D.neg D.spectrum,hn',D.plus,D.minus,hb]
    ring
  rcases D.common_slow hn with h₁|h₁
  · rwa [abs_neg,hb,abs_neg,abs_of_pos D.pos] at h₁
  rwa [abs_neg,abs_of_pos D.pos] at h₁

theorem FastSlice.regular_levels_six (H : FastSlice h p q r) (hn : n = 6)
    (hx : gradFun G f x = 0) (hf : f x ≠ 3) :
    Module.finrank ℝ (weightSpace G x 0) = 0 := by
  rcases H.nullity_at_six hn hx with h₀|⟨h₀,hp,hq⟩
  · exact h₀
  obtain ⟨_,_,D⟩ := H.rank_four_point hx hp hq (by omega)
  exact (hf (D.middle_six hn).1).elim

theorem FastSlice.center_sum (H : FastSlice h p q r) (hn : n = 6) :
    ∃ S : Finset M, (∀ y, y ∈ S ↔ gradFun G f y = 0 ∧ f y ≠ 3) ∧
      ∑ y ∈ S, (3 - f y)^2 / coeff G y 3 = 0 ∧
      ∀ σ z : ℝ, σ*(3-z) ≤ 0 →
        ∑ y ∈ S, σ * (max (σ*(f y-z)) 0)^2 / coeff G y 3 ≤ 0 := by
  have hb (y) (hy : y ∈ criticalLevel G f 3) : Module.finrank ℝ (weightSpace G y 0) ≤ 2 :=
    (H.nullity_at_six hn hy.1).elim (fun e => e.trans_le (by decide)) (fun h => h.1.le)
  have hi (y) (hy : gradFun G f y = 0) (hne : f y ≠ 3) := H.regular_levels_six hn hy hne
  obtain ⟨S,hS,h₀⟩ := H.power_sum (m := 2) hn (by decide) 3 hb hi
  exact ⟨S,hS,h₀,fun _ _ hz => H.truncated_six hn hb hi hS hz⟩


end Soliton
end AncientKRF
end
