import KRFRank.ComplementSpeed

/-! # A compact obstruction has nontrivial fastest return and complementary slower weights -/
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


theorem CompactFailure.mixed_speeds (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      ∃ hc : CompactSpace B.N, letI := hc
        ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯)
          (hs : StrictShrinker g B.complex f) (p q : B.N) (r : ℝ),
          FastSlice hs p q r ∧
          (action hs.kahler f (2*Real.pi/r) : B.N → B.N) ≠ id ∧
          (∀ x, gradFun g f x = 0 → ∃ (b : ℝ) (v : TangentSpace (𝓡 d) x),
            g.inner x v v = 1 ∧ Weight g x v b ∧ 0 < |b| ∧ |b| < r) ∧
          (∃ b : ℝ, 0 < b ∧ b < r ∧
            (∃ u : TangentSpace (𝓡 d) p, g.inner p u u = 1 ∧ Weight g p u b) ∧
            ∃ v : TangentSpace (𝓡 d) q, g.inner q v v = 1 ∧ Weight g q v (b-r)) ∧
          ∃ x y, metricScalarAt g x ≠ metricScalarAt g y := by
  obtain ⟨d,a,B,h6,hd,he,hc,g,f,hs,p,q,r,H,hn⟩ := h.fast_slice
  let := hc
  let : NeZero d := ⟨by omega⟩
  exact ⟨d,a,B,h6,hd,he,hc,g,f,hs,p,q,r,H,H.nontrivial,fun _ => H.slower,H.mixed,hn⟩

end AncientKRF
end
