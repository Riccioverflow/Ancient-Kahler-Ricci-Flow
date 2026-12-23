import KRFRank.NoncompactReduction
import KRFRank.CompactSix

/-! # Two strictly positive curvature obstructions bounded by the original Ricci rank -/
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

/-- Any failure has one of two strict positive bisectional curvature witnesses.
Their dimensions are bounded by the original Ricci rank, not the ambient dimension. -/
theorem AncientFlow.KappaSolution.strict_obstruction (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) (p : M) :
    (∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a),
      8 ≤ d ∧ d ≤ ricciRank (F.S.metric t) p ∧ Even d ∧
      CompactSpace B.N ∧ ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯),
        Soliton.StrictShrinker g B.complex f ∧
        (∃ x y, metricScalarAt g x ≠ metricScalarAt g y) ∧ ∃ x y, f x ≠ f y) ∨
    (∃ (d : ℕ) (c : ℝ) (B : RicciFactor.{u} d c),
      6 ≤ d ∧ d ≤ ricciRank (F.S.metric t) p ∧ Even d ∧
      ¬ CompactSpace B.N ∧ ¬ B.Decomposes ∧
      (∃ b < (0:ℝ), ∀ s ≤ b, StrictBK (B.flow.S.metric s) B.complex) ∧
      ∀ q, ¬ SphereAt B.complex q) := by
  obtain ⟨m,k,C,_,_,_,hr,hC⟩ := h.classification_or_large.resolve_left hf
  rw [hr t ht p]
  by_cases hc : CompactSpace C.N
  · obtain ⟨d,a,B,h₆,hd,he,hB,g,f,hs,hg,hf'⟩ := (C.solution.compact_failure hC).strict_shrinker
    have h₈ : 8 ≤ d := by
      by_contra! hl
      obtain ⟨j,hj⟩ := he
      let : NeZero d := ⟨by omega⟩
      obtain ⟨x,y,hxy⟩ := hf'
      exact hxy (hs.constant_six (by omega) x y)
    exact .inl ⟨d,a,B,h₈,hd,he,hB,g,f,hs,hg,hf'⟩
  exact .inr (C.irreducible_noncompact hc)

theorem AncientFlow.KappaSolution.strict_obstruction_lt_eight (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric t) p < 8) :
    ricciRank (F.S.metric t) p = 6 ∧
    ∃ (c : ℝ) (B : RicciFactor.{u} 6 c), ¬ CompactSpace B.N ∧ ¬ B.Decomposes ∧
      (∃ b < (0:ℝ), ∀ s ≤ b, StrictBK (B.flow.S.metric s) B.complex) ∧
      ∀ q, ¬ SphereAt B.complex q := by
  obtain ⟨m,_,_,_,⟨j,hj⟩,_,he,_⟩ := h.classification_or_large.resolve_left hf
  rcases h.strict_obstruction hf ht p with ⟨_,_,_,ha,hb,_⟩ | ⟨d,c,B,ha,hb,_,hB⟩
  · omega
  have hm := he t ht p
  have hd : d = 6 := by omega
  subst hd
  exact ⟨by omega,c,B,hB⟩

end AncientKRF
end
