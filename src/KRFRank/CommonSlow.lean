import KRFRank.LeastSpectrum

/-! # A shared slow period and cancellation of the two end terms -/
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

theorem RankFourPoint.common_slow (D : RankFourPoint H x a b) (hn : n = 6) :
    CriticalPeriod G f |-b| ∨ CriticalPeriod G f |-a| := by
  rcases D.resonance_six hn with hl|hu
  · apply Or.inl
    rw [abs_neg]
    refine h.full_period D.critical (abs_pos.mpr D.neg.ne) ?_
    intro w c hw hc
    rcases D.spectrum _ _ hw hc with e|e|e
    · rwa [e]
    · rw [e]
      exact (angle_at_period (abs_pos.mpr D.neg.ne) (.inr rfl)).1
    rw [e,zero_mul,Real.cos_zero]
  · apply Or.inr
    rw [abs_neg]
    refine h.full_period D.critical (abs_pos.mpr D.pos.ne') ?_
    intro w c hw hc
    rcases D.spectrum _ _ hw hc with e|e|e
    · rw [e]
      exact (angle_at_period (abs_pos.mpr D.pos.ne') (.inr rfl)).1
    · rwa [e]
    rw [e,zero_mul,Real.cos_zero]

omit [SigmaCompactSpace M] in
theorem RankFourPoint.ends_cancel (S : RankFourPoint H x a b) (hn : n = 6)
    (hu : SingleSlow G p r ∨ SingleSlow G q (-r)) :
    (f x-f p)^2 / coeff G p 3 = 64/r ∧ (f x-f q)^2 / coeff G q 3 = -(64/r) := by
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := S.paired_ends hn.ge hu
  have ha := S.pos
  have hd := S.neg
  have hr := H.pos
  have hn' : (n:ℝ) = 6 := by exact_mod_cast hn
  constructor
  · obtain ⟨v,hv,hv'⟩ := H.first
    have hc := h.weight_product (m := 2) hn
      (show Module.finrank ℝ (weightSpace G p (-b)) = 4 by omega)
      (unit_nonzero hv) hv' (by linarith only [ha,he])
    rw [show 3 = (2:ℕ)+1 by decide,hc,h₁,hn']
    field_simp [hd.ne]
    ring
  · obtain ⟨v,hv,hv'⟩ := H.last
    have hc := h.weight_product (m := 2) hn
      (show Module.finrank ℝ (weightSpace G q (-a)) = 4 by omega)
      (unit_nonzero hv) hv' (by linarith only [hd,he])
    rw [show 3 = (2:ℕ)+1 by decide,hc,← neg_sub (f q),h₂,hn']
    field_simp
    ring


end Soliton
end AncientKRF
end
