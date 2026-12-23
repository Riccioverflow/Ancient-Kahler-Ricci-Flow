import FullKRF.RealDecomposition
import KRFRank.CompactSplit

/-! # A fixed splitting of a compact flow splits every compact slice -/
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
theorem FlowSplit.compact [CompactSpace M] (S : FlowSplit F) :
    CompactSpace S.A.X ∧ CompactSpace S.B.X := by
  let : CompactSpace (S.A.X × S.B.X) := S.e.symm.toHomeomorph.compactSpace
  exact ⟨(show Function.Surjective (@Prod.fst S.A.X S.B.X) from
    fun x => ⟨(x,Classical.arbitrary S.B.X),rfl⟩).compactSpace continuous_fst,
    (show Function.Surjective (@Prod.snd S.A.X S.B.X) from
    fun y => ⟨(Classical.arbitrary S.A.X,y),rfl⟩).compactSpace continuous_snd⟩

theorem FlowSplit.splits [CompactSpace M] (S : FlowSplit F) (ht : t ≤ 0) :
    ¬ NoCompactSplit (F.S.metric t) := by
  let : NeZero S.k := ⟨S.left.ne'⟩
  let : NeZero S.l := ⟨S.right.ne'⟩
  let : CompactSpace S.A.X := S.compact.1
  let : CompactSpace S.B.X := S.compact.2
  intro h
  exact h S.k S.l S.A.X S.B.X _ _ S.e (S.metric t ht)

end Paper
end AncientKRF
end
