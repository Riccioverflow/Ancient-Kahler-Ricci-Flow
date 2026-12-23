import KRFRank.FailureCompact

/-! # Theorem 3.3 through complex dimension three and for noncompact complex fourfolds -/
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

/-- Theorem 3.3 in any ambient dimension if the real Ricci rank is at most seven
at one spacetime point. -/
theorem AncientFlow.KappaSolution.theorem_3_3_of_rank_lt_eight (h : F.KappaSolution J κ)
    {t : ℝ} (ht : t ≤ 0) {p : M} (hr : ricciRank (F.S.metric t) p < 8) :
    Classification F J := by
  by_contra hf
  obtain ⟨d,hd,_,hr',_⟩ := h.failure_to_compact hf ht p
  omega

/-- All compact and noncompact κ-solutions in complex dimension at most three. -/
theorem AncientFlow.KappaSolution.theorem_3_3_lt_eight (h : F.KappaSolution J κ)
    (hd : n < 8) : Classification F J := by
  by_contra hf
  obtain ⟨d,hd',_,_,hle,_⟩ := h.failure_to_compact hf le_rfl (Classical.arbitrary M)
  omega

/-- Noncompact κ-solutions in complex dimension at most four. -/
theorem AncientFlow.KappaSolution.theorem_3_3_noncompact_lt_ten (h : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n < 10) : Classification F J := by
  by_contra hf
  obtain ⟨d,hd',_,_,_,hle,_⟩ := h.failure_to_compact hf le_rfl (Classical.arbitrary M)
  have := hle hn
  omega

theorem AncientFlow.KappaSolution.shrinker_obstruction (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) (p : M) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a),
      8 ≤ d ∧ d ≤ ricciRank (F.S.metric t) p ∧ d ≤ n ∧ (¬ CompactSpace M → d + 2 ≤ n) ∧
      Even d ∧ CompactSpace B.N ∧ ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯),
        StrictShrinker g B.complex f ∧
        (∃ x y, metricScalarAt g x ≠ metricScalarAt g y) ∧ ∃ x y, f x ≠ f y := by
  obtain ⟨m,_,_,hr,hm,hn,hc⟩ := h.failure_to_compact hf ht p
  obtain ⟨d,a,B,h₆,hd,hev,hB,g,f,hs,hg,hf'⟩ := hc.strict_shrinker
  have h₈ : 8 ≤ d := by
    by_contra! hl
    obtain ⟨j,hj⟩ := hev
    let : NeZero d := ⟨by omega⟩
    obtain ⟨x,y,hxy⟩ := hf'
    exact hxy (hs.constant_six (by omega) x y)
  exact ⟨d,a,B,h₈,hd.trans hr,hd.trans hm,fun hnc => (Nat.add_le_add_right hd 2).trans (hn hnc),
    hev,hB,g,f,hs,hg,hf'⟩

/-- The statement for all real dimensions through a specified bound. -/
def ClassificationThrough (N : ℕ) : Prop :=
  ∀ d ≤ N, ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [IsManifold (𝓡 d) ∞ X] [T2Space X] [SigmaCompactSpace X] [ConnectedSpace X]
    (G : AncientFlow (𝓡 d) X) (A : TangentJ (𝓡 d) X) (a : ℝ),
      G.KappaSolution A a → Classification G A

theorem classification_through_iff_compact :
    ClassificationThrough.{u} n ↔ ∀ d ≤ n, ¬ CompactFailure.{u} d := by
  constructor
  · rintro h d hd ⟨a,B,_,hf⟩
    exact hf (h d hd B.N B.flow B.complex a B.solution)
  intro hc d hd X _ _ _ _ _ _ G A a h
  by_contra hf
  obtain ⟨m,_,_,_,hm,_,hB⟩ := h.failure_to_compact hf le_rfl (Classical.arbitrary X)
  exact hc m (hm.trans hd) hB

theorem classification_through_iff_soliton :
    ClassificationThrough.{u} n ↔ ¬ ∃ d ≤ n, SolitonFailure.{u} d := by
  rw [classification_through_iff_compact,← compact_failure_iff_soliton]
  simp

end AncientKRF
end
