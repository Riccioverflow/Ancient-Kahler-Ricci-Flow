import FullKRF.ScaleUpgrade
import FullKRF.RealSplitParallel
import FullKRF.ThreeCompact

/-! # Dimension reduction to compact, simply connected flows with no fixed product decomposition -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open Symmetry

namespace RealLeaf

/-- A remaining compact case. The leaf itself includes simple connectivity,
completeness, weak PIC₂ and the Type-I estimate. -/
structure Obstruction (P : RealLeaf.{u} n) : Prop where
  dim : 4 ≤ n
  compact : CompactSpace P.X
  nc : ∃ c : ℝ, P.flow.Noncollapsed c
  unsplit : ¬ Nonempty (FlowSplit P.flow)
  varies : ¬ ParallelCurvature (P.flow.S.metric 0)

theorem reduction (P : RealLeaf.{u} n) (h : RealKappa P.flow κ)
    (hn : ¬ ParallelCurvature (P.flow.S.metric 0)) :
    ∃ d ≤ n, ∃ Q : RealLeaf.{u} d, Q.Obstruction := by
  induction n using Nat.strong_induction_on generalizing κ with
  | ind n ih =>
    have hd : 3 < n := by
      by_contra! hl
      exact hn (h.flow_iff_parallel.mp (theorem_1_2_le_three P.pic P.typeI h.nc hl))
    by_cases hs : Nonempty (FlowSplit P.flow)
    · obtain ⟨S⟩ := hs
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := S.kappa h P.typeI
      by_cases hx : ParallelCurvature (S.A.flow.S.metric 0)
      · have hy : ¬ ParallelCurvature (S.B.flow.S.metric 0) :=
          fun hy => hn (S.parallel le_rfl hx hy)
        obtain ⟨d,hd,H⟩ := ih _ S.smaller.2 S.B hb hy
        exact ⟨d,hd.trans S.smaller.2.le,H⟩
      obtain ⟨d,hd,H⟩ := ih _ S.smaller.1 S.A ha hx
      exact ⟨d,hd.trans S.smaller.1.le,H⟩
    have hc : CompactSpace P.X := by
      by_contra hnc
      let : NoncompactSpace P.X := not_compactSpace_iff.mp hnc
      exact hs (h.split_noncompact P.typeI hd.le)
    exact ⟨n,le_rfl,P,hd,hc,⟨κ,h.nc⟩,hs,hn⟩

end RealLeaf

theorem FlowSplit.reduction (S : FlowSplit F) (h : RealKappa F κ) (hi : F.IsTypeI)
    (hn : ¬ ParallelCurvature (F.S.metric 0)) :
    ∃ d < n, ∃ P : RealLeaf.{u} d, P.Obstruction := by
  obtain ⟨⟨_,ha⟩,⟨_,hb⟩⟩ := S.kappa h hi
  by_cases hx : ParallelCurvature (S.A.flow.S.metric 0)
  · obtain ⟨d,hd,H⟩ := S.B.reduction hb (fun hy => hn (S.parallel le_rfl hx hy))
    exact ⟨d,hd.trans_lt S.smaller.2,H⟩
  obtain ⟨d,hd,H⟩ := S.A.reduction ha hx
  exact ⟨d,hd.trans_lt S.smaller.1,H⟩

end Paper
end AncientKRF
end
