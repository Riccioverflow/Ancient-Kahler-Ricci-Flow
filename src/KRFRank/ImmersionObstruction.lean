import KRFRank.CompactObstructions
import KRFRank.SymmetricFields

/-! # The only sphere still needed is one immersed rational curve -/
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

open Sphere.Dolbeault

theorem AncientFlow.KappaSolution.immersion_obstruction (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) (p : M) :
    (∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a),
      8 ≤ d ∧ d ≤ ricciRank (F.S.metric t) p ∧ Even d ∧
      CompactSpace B.N ∧ ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯),
        StrictShrinker g B.complex f ∧
        (∃ x y, metricScalarAt g x ≠ metricScalarAt g y) ∧ ∃ x y, f x ≠ f y) ∨
    (∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a),
      4 ≤ d ∧ d + 2 ≤ ricciRank (F.S.metric t) p ∧ Even d ∧
      CompactHermitianSymmetric B.flow B.complex ∧
      Sphere.Curved (B.flow.S.metric 0) B.complex ∧ ¬ ImmersedSphere B.complex) := by
  rcases h.compact_obstructions hf ht p with hs | ⟨d,a,B,h₄,hr,he,hb,hc,hn⟩
  · exact .inl hs
  let : NeZero d := ⟨by omega⟩
  exact .inr ⟨d,a,B,h₄,hr,he,hb,hc,fun hi => hn (symmetric_dominated hb hi)⟩

theorem AncientFlow.KappaSolution.immersion_obstruction_six (h : F.KappaSolution J κ)
    (hf : ¬ Classification F J) {t : ℝ} (ht : t ≤ 0) {p : M}
    (hr : ricciRank (F.S.metric t) p < 8) :
    ricciRank (F.S.metric t) p = 6 ∧
    ∃ (a : ℝ) (B : RicciFactor.{u} 4 a),
      CompactHermitianSymmetric B.flow B.complex ∧
      Sphere.Curved (B.flow.S.metric 0) B.complex ∧ ¬ ImmersedSphere B.complex := by
  obtain ⟨hr, a,B,hs,hc,hd⟩ := h.curve_obstruction_six hf ht hr
  exact ⟨hr,a,B,hs,hc,fun hi => hd (symmetric_dominated hs hi)⟩

end AncientKRF
end
