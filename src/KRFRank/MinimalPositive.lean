import KRFRank.NonconstantObstruction
import KRFRank.BlockAlternative

/-! # Strict bisectional positivity of a minimal compact obstruction -/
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

theorem CompactFailure.minimal_positive (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      CompactSpace B.N ∧ ¬ Classification B.flow B.complex ∧
      (∀ i < d, ¬ CompactFailure.{u} i) ∧
      (∀ s ≤ 0, NoCompactSplit (B.flow.S.metric s)) ∧
      ∃ t < (0:ℝ), ∃ σ > (0:ℝ), ∃ f : C^∞⟮𝓡 d,B.N;ℝ⟯,
        gradientRicciSoliton (B.flow.S.metric t) f σ ∧
        hamiltonNormalized (B.flow.S.metric t) f σ ∧
        (∃ x y, B.flow.S.scalar t x ≠ B.flow.S.scalar t y) ∧
        (∃ x y, f x ≠ f y) ∧
        ¬ ParallelCurvature (B.flow.S.metric t) ∧
        StrictBK (B.flow.S.metric t) B.complex := by
  obtain ⟨d,a,B,h6,hd,he,hc,hf,hmin,hs,t,ht,σ,hσ,f,hg,hn,hr,hf',hp⟩ := h.minimal_nonconstant
  let : NeZero d := ⟨by omega⟩
  let : CompactSpace B.N := hc
  exact ⟨d,a,B,h6,hd,he,hc,hf,hmin,hs,t,ht,σ,hσ,f,hg,hn,hr,hf',hp,
    ((hs t ht.le).parallel_or_positive B.solution ht).resolve_left hp⟩

end AncientKRF
end
