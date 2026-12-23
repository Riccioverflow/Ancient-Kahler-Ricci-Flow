import FullKRF.RealScalar
import KRFSurface.Entry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSurfaceFixedCover

/-! # A nonflat real two-dimensional κ-solution has one round covering at all times
The scalar noncollapsing conversion follows KRFSurface.Entry. -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF.Paper.RealSurface
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
universe u
variable {n : ℕ}
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

open Surface DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

theorem nonneg (h : RealKappa F κ) (t : ℝ) (ht : t ≤ 0) (x : M) :
    0 ≤ metricScalarAt (F.S.metric t) x :=
  (show RealPropagation.RicNonneg (F.S.metric t) x from (h.pic t ht x).ricci x).scalar

theorem operator (h : RealKappa F κ) (hn : n = 2) (t : ℝ) (ht : t ≤ 0) :
    Cover.NonnegativeOperator (F.S.metric t) := by
  intro x
  exact mem_curvatureOperatorNonnegativeCone_of_finrank_two
    (by rw [finrank_euclideanSpace_fin,hn]) (F.S.metric t) x (nonneg h t ht x)

private theorem control {r R : ℝ} (hr : 0 < r) (h : r^4 * R^2 ≤ 1) : R ≤ 1/r^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  have he : (R*r^2)^2 ≤ 1 := by convert h using 1; ring
  nlinarith

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2

/-- In real dimension two the norm of Rm is the absolute scalar curvature.
The scalar test therefore gives the real noncollapsing condition at the
original value of κ, with the terminal time included. -/
theorem real_solution [ConnectedSpace M] (h : RealKappa F κ) (hn : n = 2)
    {s : ℝ} (hs : s ≤ 0) {z : M} (hz : metricRm04At (F.S.metric s) z ≠ 0) (p : M) :
    IsAncientKappaSolution κ (pointed F p) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 := by
    rw [finrank_euclideanSpace_fin,hn]
  obtain ⟨C,_,hC⟩ := h.bounded
  refine ⟨(h.nc 0 le_rfl).1,rfl,rfl,(inferInstance : ConnectedSpace M),
    fun t ht => (F.complete t ht).complete,?_,⟨(n:ℝ)^2*C,?_⟩,?_,?_⟩
  · intro t ht x k c v w
    have he := mem_algebraicCurvatureOperatorNonnegativeCone.mp (operator h hn t ht x) k c v w
    simp only [algebraicCurvatureOperatorQuadraticEval,tensor04StandardAt] at he
    simp only [pointed,SolutionFamily.rm04,metricRm04_apply]
    exact he
  · intro t ht x
    refine ⟨nonneg h t ht x,?_⟩
    apply (scalar_le_norm (F.S.metric t) x).trans
    rw [finrank_euclideanSpace_fin]
    exact mul_le_mul_of_nonneg_left (hC t ht x) (sq_nonneg _)
  · intro time B hB
    have ht : (time : ℝ) ≤ 0 := time.property
    refine ⟨(h.nc _ ht).1,(h.nc _ ht).2 B.center B.radius B.radius_pos ?_⟩
    intro x hx
    apply control B.radius_pos
    rw [← metricRm_normSq_eq_scalar_sq_of_finrank_two _ hd x]
    have hx' := hB x hx
    simp only [pointed,RicciFlow.Noncollapsing.FlowMetricBall.rmNormSq,
      SolutionFamily.rm04,metricRm04_apply] at hx'
    exact hx'
  · refine ⟨s,hs,z,fun he => hz ?_⟩
    simp only [pointed,PointedFlowData.rmNormSq,SolutionFamily.rm04,metricRm04_apply] at he
    exact (FiberMetric.normSq0S_eq_zero_iff (F.S.metric s) z 4 _).mp he

theorem round [ConnectedSpace M] (h : RealKappa F κ) (hd : n = 2) (hn : Nonflat F) :
    CompactSpace M ∧ ∃ T > (0:ℝ), ∃ q : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → M,
      IsLocalDiffeomorph (𝓡 2) (𝓡 n) ∞ q ∧ IsCoveringMap q ∧ Function.Surjective q ∧
      ∀ t ≤ 0, ∀ x v w, (F.S.metric t).inner (q x)
        (mfderiv (𝓡 2) (𝓡 n) q x v) (mfderiv (𝓡 2) (𝓡 n) q x w) =
          (2 * (T-t)) * (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner x v w := by
  let : NeZero n := ⟨by omega⟩
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 2 := by
    rw [finrank_euclideanSpace_fin,hd]
  obtain ⟨s,hs,z,hz⟩ := hn
  have ha := real_solution h hd hs hz z
  obtain ⟨hT,pr,hpr,hc,hu,hi,_⟩ := ancientKappaSurface_fixed_round_cover (pointed F z) ha hd'
  exact ⟨ancientKappaSurface_compact (pointed F z) ha hd',_,hT,pr,hpr,hc,hu,hi⟩

end AncientKRF.Paper.RealSurface
end
