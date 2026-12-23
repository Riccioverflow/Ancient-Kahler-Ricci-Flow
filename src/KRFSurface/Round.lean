import KRFSurface.Entry
import KRFCover.Simply
import KRFWhole.Flat
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceFixedCover
import DifferentialGeometry.Topology.Covering.SimplyConnected

/-! # A nonflat Kähler κ-surface is round on the original manifold at all times -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF.Surface
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
universe u
variable {n : ℕ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

abbrev TwoSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable [ConnectedSpace M]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2

/-- The covering is removed using positivity on complex lines and the fixed-point
argument. The same isometry realizes the entire shrinking round family. -/
theorem round (h : F.KappaSolution J κ) (hn : n = 2)
    {s : ℝ} (hs : s ≤ 0) {z : M} (hz : metricRm04At (F.S.metric s) z ≠ 0) :
    CompactSpace M ∧ SimplyConnectedSpace M ∧ Cover.NonnegativeOperator (F.S.metric 0) ∧
    (∀ x (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < ricciTensor (F.S.metric 0) x v v) ∧
    ∃ T > (0:ℝ), ∃ e : TwoSphere ≃ₘ⟮𝓡 2,𝓡 n⟯ M,
      ∀ t ≤ 0, ∀ x v w,
        (F.S.metric t).inner (e x) (mfderiv (𝓡 2) (𝓡 n) e x v) (mfderiv (𝓡 2) (𝓡 n) e x w) =
          (2 * (T-t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
  let : NeZero n := ⟨by omega⟩
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 := by
    rw [finrank_euclideanSpace_fin,hn]
  have ha := real_solution h hn hs hz z
  let : CompactSpace M := ancientKappaSurface_compact (pointed F z) ha hd
  have hr (x : M) (v : TangentSpace (𝓡 n) x) (hv : v ≠ 0) :
      0 < ricciTensor (F.S.metric 0) x v v := by
    rw [ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two _ hd]
    have hp : 0 < metricScalarAt (F.S.metric 0) x :=
      ancientKappaSurface_scalar_pos (pointed F z) hd ha le_rfl x
    exact mul_pos (div_pos hp (by norm_num)) ((F.S.metric 0).pos x v hv)
  have hop := operator h hn 0 le_rfl
  let : SimplyConnectedSpace M := Cover.simply_of_positive h
    (Cover.positive_holomorphic (h.kahler _ le_rfl) hop hr)
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin n)) M
  let : ConnectedSpace TwoSphere :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (show 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) by
        rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
        exact_mod_cast (by decide : 1 < (3:ℕ))) 0 zero_le_one)
  obtain ⟨hT,pr,hpr,hc,_,hi,_⟩ := ancientKappaSurface_fixed_round_cover (pointed F z) ha hd
  let q : TwoSphere → M := pr
  have HC : IsCoveringMap q := hc
  have HD : IsLocalDiffeomorph (𝓡 2) (𝓡 n) ∞ q := hpr
  exact ⟨inferInstance,inferInstance,hop,hr,_,hT,HC.diffeomorphSc HD,hi⟩

end AncientKRF.Surface
end
