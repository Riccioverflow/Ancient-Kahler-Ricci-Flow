import KRFRank.ConstantSix

/-! # Theorem 3.3 on compact manifolds of real dimension at most six -/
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

theorem CompactFailure.at_least_eight (hf : CompactFailure.{u} n) : 8 ≤ n := by
  obtain ⟨d,_,B,h₆,hd,⟨k,hk⟩,hc,_,_,hs,_,x,y,hxy⟩ := hf.strict_shrinker
  let : CompactSpace B.N := hc
  let : NeZero d := ⟨by omega⟩
  by_contra! hn
  exact hxy (hs.constant_six (by omega) x y)

/-- The full ancient flow classification on compact manifolds through
complex dimension three, allowing vanishing bisectional curvatures. -/
theorem AncientFlow.KappaSolution.theorem_3_3_compact_lt_eight [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n < 8) : Classification F J := by
  by_contra hf
  exact hd.not_ge (h.compact_failure hf).at_least_eight

theorem AncientFlow.KappaSolution.theorem_3_3_compact_six [CompactSpace M]
    (h : F.KappaSolution J κ) (hd : n = 6) : Classification F J :=
  h.theorem_3_3_compact_lt_eight (by omega)

theorem Product.RicciFactor.symmetric_compact_lt_eight {d : ℕ} (B : RicciFactor.{u} d κ)
    [CompactSpace B.N] (hd : 2 ≤ d) (hl : d < 8) : CompactHermitianSymmetric B.flow B.complex :=
  (B.symmetric_iff_parallel hd).mpr (B.solution.classification_iff_parallel_past.mp
    (B.solution.theorem_3_3_compact_lt_eight hl))

theorem AncientFlow.KappaSolution.classification_iff_compact_model_lt_eight
    (h : F.KappaSolution J κ) {t : ℝ} (ht : t ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric t) p < 8) :
    Classification F J ↔ CompactModel F J κ (ricciRank (F.S.metric t) p) := by
  refine ⟨fun hc => h.compact_model_of_parallel ht (hc.parallel ht) p, fun hm => ?_⟩
  by_cases hl : ricciRank (F.S.metric t) p < 6
  · exact h.theorem_3_3_of_rank_lt_six ht hl
  obtain ⟨hsc,k,c,B,he,_,hB,hmodel⟩ := hm
  let : CompactSpace B.N := hB
  exact .inr ⟨hsc,_,k,c,B,by omega,he,B.symmetric_compact_lt_eight (by omega) hr,hmodel⟩

end AncientKRF
end
