import KRFRank.Oscillation

/-! # Backward scalar oscillation in arbitrary dimension and real Ricci rank at most four -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open TwoPlanes Backward

open Symmetry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

open Filter

omit [ConnectedSpace M] in
theorem Product.Models.oscillation_factor {k d : ℕ} {B : RicciFactor.{u} d κ}
    (h : Product.Models B k F J) {s ε : ℝ} (hs : 0 ≤ s) (ho : SmallOscillation F s ε) :
    SmallOscillation B.flow s ε := by
  obtain ⟨e,_,he⟩ := h
  have hw (x : B.N) : F.S.scalar (-s) (e (x,0)) = B.flow.S.scalar (-s) x := by
    change metricScalarAt (F.S.metric (-s)) (e (x,0)) = _
    rw [← metricScalar_cross _ e,he _ (neg_nonpos.mpr hs),metricScalarAt_productMetric,
      euclideanMetric_scalarCurvature,add_zero]
    rfl
  intro x y
  rw [← hw x,← hw y]
  exact ho _ _

theorem AncientFlow.KappaSolution.classification_iff_oscillation_rank_lt_six
    (h : F.KappaSolution J κ) {s : ℝ} (hs : s ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric s) p < 6) :
    Classification F J ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ a in atTop, SmallOscillation F a ε := by
  constructor
  · intro hf ε hε
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha x y
    rw [hf.scalar_constant (neg_nonpos.mpr ha) x y,sub_self]
    exact hε.le
  intro ho
  rcases h.classification_or_factor with hh|⟨d,_,_,_,_,⟨i,hi⟩,hd,_,he,_⟩
  · exact hh
  have h₁ := he s hs p
  obtain ⟨_,k,B,_,_,hm⟩ := h.rank_four_compact hs
    (show ricciRank (F.S.metric s) p = 4 by omega)
  have hB : Classification B.flow B.complex := by
    apply (B.solution.classification_iff_oscillation_four rfl).mpr
    intro ε hε
    exact ((ho ε hε).and_eventually (eventually_ge_atTop (0:ℝ))).mono
      (fun _ ha => hm.oscillation_factor ha.2 ha.1)
  apply h.classification_iff_parallel.mpr
  exact fun t ht => (hm.parallel_iff_factor ht).mpr (hB.parallel ht)

theorem AncientFlow.KappaSolution.oscillation_gap_rank_lt_six
    (h : F.KappaSolution J κ) {s : ℝ} (hs : s ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric s) p < 6) (hf : ¬ Classification F J) :
    ∃ ε > (0:ℝ), ∀ᶠ a in atTop, ∃ x y,
      ε < a * F.S.scalar (-a) x - a * F.S.scalar (-a) y := by
  rw [h.classification_iff_oscillation_rank_lt_six hs hr] at hf
  unfold SmallOscillation at hf
  push Not at hf
  exact hf

end AncientKRF
end
