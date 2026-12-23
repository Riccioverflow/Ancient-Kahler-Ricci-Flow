import KRFBackward.Full

/-! # The backward limit restricted to times at or before its marked slice -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}


attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle



open Set
theorem marked_ancient (c : Seed B) :
    ∃ G : AncientFlow (𝓡 n) (space c).M, G.S = family c ∧
      G.S.metric 0 = (space c).metric ∧ G.KappaSolution (complex c) κ := by
  let G : AncientFlow (𝓡 n) (space c).M :=
    { S := family c
      complete := fun t ht => ⟨complete c t (ht.trans_lt zero_lt_one)⟩
      smooth := (joint_smooth c).mono (fun x hp => ⟨lt_of_le_of_lt (show x.1 ≤ 0 from hp.1) zero_lt_one,hp.2⟩)
      equation := fun t ht x v w =>
        (evolution c t (ht.trans_lt zero_lt_one) x v w).hasDerivWithinAt }
  refine ⟨G,rfl,initial c,fun t ht => kahler c t (ht.trans_lt zero_lt_one),
    fun t ht => bk c t (ht.trans_lt zero_lt_one),⟨B.C,B.cp.le,?_⟩,
    fun t ht => noncollapsed c t (ht.trans_lt zero_lt_one)⟩
  intro t ht x
  exact (bounded c t (ht.trans_lt zero_lt_one) x).trans
    (div_le_self B.cp.le (by linarith))

end Backward
end AncientKRF
end
