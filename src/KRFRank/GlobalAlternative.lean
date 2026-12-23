import KRFRank.FixedExchange

/-! # A fixed product on the full ancient interval, or strict bisectional curvature in the distant past -/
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






namespace Product.RicciFactor

variable (C : RicciFactor.{u} n κ)

theorem fixed_or_strict (hd : 2 ≤ n) (hn : ¬ CompactSpace C.N) :
    (∃ m, Rectangles.Fixed C.flow m) ∨
    ∃ b < (0:ℝ), ∀ s ≤ b, StrictBK (C.flow.S.metric s) C.complex := by
  let : NeZero n := ⟨by omega⟩
  refine or_iff_not_imp_right.mpr fun hs => C.solution.fixed_exchange C.positive ?_
  push Not at hs
  intro t ht
  obtain ⟨s,hst,hp⟩ := hs t ht
  exact ⟨s,hst,(C.split_or_positive hd hn (hst.trans_lt ht)).resolve_right hp⟩

theorem fixed_of_sphere (hd : 2 ≤ n) (hn : ¬ CompactSpace C.N)
    {p : C.N} (hp : SphereAt C.complex p) : ∃ m, Rectangles.Fixed C.flow m := by
  let : NeZero n := ⟨by omega⟩
  exact C.solution.fixed_exchange C.positive fun t ht =>
    ⟨t,le_rfl,C.split_of_sphere hd hn hp ht⟩

end Product.RicciFactor

end AncientKRF
end
