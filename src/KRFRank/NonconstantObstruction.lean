import KRFRank.ScalarClassification
import KRFRank.MinimalSoliton

/-! # Any compact failure forces a nonconstant soliton potential and nonconstant scalar curvature -/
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

theorem CompactFailure.minimal_nonconstant (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      CompactSpace B.N ∧ ¬ Classification B.flow B.complex ∧
      (∀ i < d, ¬ CompactFailure.{u} i) ∧
      (∀ s ≤ 0, NoCompactSplit (B.flow.S.metric s)) ∧
      ∃ t < (0:ℝ), ∃ σ > (0:ℝ), ∃ f : C^∞⟮𝓡 d,B.N;ℝ⟯,
        gradientRicciSoliton (B.flow.S.metric t) f σ ∧
        hamiltonNormalized (B.flow.S.metric t) f σ ∧
        (∃ x y, B.flow.S.scalar t x ≠ B.flow.S.scalar t y) ∧
        (∃ x y, f x ≠ f y) ∧
        ¬ ParallelCurvature (B.flow.S.metric t) := by
  obtain ⟨d,a,B,h6,hd,he,hc,hf,hmin,hs,t,ht,σ,hσ,f,hg,hn,hp⟩ := h.minimal_soliton
  let : NeZero d := ⟨by omega⟩
  let : CompactSpace B.N := hc
  have hr : ∃ x y, B.flow.S.scalar t x ≠ B.flow.S.scalar t y := by
    by_contra! hh
    exact hp ((hs t ht.le).parallel_scalar ht.le B.solution hh)
  refine ⟨d,a,B,h6,hd,he,hc,hf,hmin,hs,t,ht,σ,hσ,f,hg,hn,hr,?_,hp⟩
  by_contra! hh
  obtain ⟨x,y,hr⟩ := hr
  let g := B.flow.S.metric t
  have hconst : (f : B.N → ℝ) = fun _ => f x := funext (fun z => hh z x)
  have hx (z) : metricScalarAt g z = σ * f x := by
    have hk := hn z
    change metricScalarAt g z + g.inner z (gradientFun g (f : B.N → ℝ) z)
      (gradientFun g (f : B.N → ℝ) z) = σ * (f : B.N → ℝ) z at hk
    rw [hconst,gradientFun_const,map_zero,add_zero] at hk
    exact hk
  exact hr ((hx x).trans (hx y).symm)

end AncientKRF
end
