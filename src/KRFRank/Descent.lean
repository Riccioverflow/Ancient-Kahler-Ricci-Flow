import KRFRank.Model
import KRFRank.Compact
import KRFRank.Holomorphic

/-! # Descent with only compactness of the positive Ricci factor -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


/-- The general compact case of the simple connectivity assertion in the revision. -/
theorem AncientFlow.KappaSolution.simply_of_compact [CompactSpace M]
    (h : F.KappaSolution J κ) : SimplyConnectedSpace M := by
  by_cases hz : n = 0
  · let : Subsingleton M := Whole.point (𝓡 n) M (by simpa)
    infer_instance
  let : NeZero n := ⟨hz⟩
  have ht : (-1:ℝ) < 0 := by norm_num
  exact Cover.simply_of_positive_at h ht.le
    (AncientFlow.positive_holomorphic h.kahler h.bk ht (h.compact_ricci_positive _ ht.le))

/-- The full fixed product descends as soon as its positive Ricci factor is compact.
No curvature operator or local symmetry hypothesis is needed. -/
theorem AncientFlow.KappaSolution.descend_compact_factor
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
    [SecondCountableTopology M] (h : F.KappaSolution J κ) {d k : ℕ} {c : ℝ}
    (B : RicciFactor.{u} d c) [CompactSpace B.N]
    (hm : Product.Models B k F.lifted (coverJ J)) :
    SimplyConnectedSpace M ∧ Product.Models B k F J := by
  obtain ⟨e,ej,eg⟩ := hm
  have ht : (-1:ℝ) < 0 := by norm_num
  have hp := AncientFlow.positive_holomorphic B.solution.kahler B.solution.bk ht (B.positive _ ht.le)
  obtain ⟨hs,f,_,fj,fg⟩ := Cover.descend_at h (g := B.flow.S.metric)
    ht.le (B.solution.kahler _ ht.le) hp (B.positive _ ht.le) e eg ej
  exact ⟨hs,f,fj,fg⟩

end AncientKRF
end
