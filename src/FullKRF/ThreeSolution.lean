import FullKRF.SoulObstruction
import FullKRF.RealSurfaceFlow
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperator.Nonnegative

/-! # Conversion to the real three-dimensional κ-solution hypotheses -/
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
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.TensorInner
open Surface DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace DimensionThree
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2

private theorem control {r R : ℝ} (hr : 0 < r) (h : r^4 * R^2 ≤ 1) :
    (3:ℝ)^2 * R ≤ 1 / (r/3)^2 := by
  have he : (R*r^2)^2 ≤ 1 := by convert h using 1; ring
  have hu : R*r^2 ≤ 1 := by nlinarith
  apply (le_div_iff₀ (by positivity : 0 < (r/3)^2)).mpr
  convert hu using 1
  ring

theorem volume (h : SliceNoncollapsed G κ) (hd : n = 3) (p : M) {r : ℝ}
    (hr : 0 < r) (hc : ∀ x ∈ riemannianBallOf G p r, r ^ 4 * rmNorm G x ^ 2 ≤ 1) :
    ENNReal.ofReal (κ/27) * ENNReal.ofReal r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
      riemannianVolumeMeasure (𝓡 n) M G (riemannianBallOf G p r) := by
  have hs : riemannianBallOf G p (r/3) ⊆ riemannianBallOf G p r :=
    fun _ hx => lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (by linarith : r/3 ≤ r))
  have hv := h.2 p (r/3) (by positivity) (fun x hx => by
    apply (scalar_le_norm G x).trans
    rw [finrank_euclideanSpace_fin,show (n:ℝ) = 3 by exact_mod_cast hd]
    exact control hr (hc x (hs hx)))
  apply le_trans _ (hv.trans (MeasureTheory.measure_mono hs))
  have hk := h.1
  rw [finrank_euclideanSpace_fin,hd,← ENNReal.ofReal_pow hr.le,
    ← ENNReal.ofReal_pow (show 0 ≤ r/3 by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hk.le]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem real_solution [ConnectedSpace M] (h : RealKappa F κ) (hn : n = 3)
    (hf : Nonflat F) (p : M) :
    IsAncientKappaSolution (κ/27) (pointed F p) := by
  obtain ⟨s,hs,z,hz⟩ := hf
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 3 := by
    rw [finrank_euclideanSpace_fin,hn]
  obtain ⟨C,_,hC⟩ := h.bounded
  have hk : 0 < κ/27 := div_pos (h.nc 0 le_rfl).1 (by norm_num)
  refine ⟨hk,rfl,rfl,(inferInstance : ConnectedSpace M),
    fun t ht => (F.complete t ht).complete,?_,⟨(n:ℝ)^2*C,?_⟩,?_,?_⟩
  · intro t ht x k c v w
    have hop := (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff_sectional
      (F.S.metric t) x hd).mpr (h.pic.standard (t := t) ht x)
    have he := mem_algebraicCurvatureOperatorNonnegativeCone.mp hop k c v w
    simp only [algebraicCurvatureOperatorQuadraticEval,tensor04StandardAt] at he
    simp only [pointed,SolutionFamily.rm04,metricRm04_apply]
    exact he
  · intro t ht x
    refine ⟨RealSurface.nonneg h t ht x,?_⟩
    apply (scalar_le_norm (F.S.metric t) x).trans
    rw [finrank_euclideanSpace_fin]
    exact mul_le_mul_of_nonneg_left (hC t ht x) (sq_nonneg _)
  · intro time B hB
    have ht : (time : ℝ) ≤ 0 := time.property
    refine ⟨hk,volume (h.nc _ ht) hn B.center B.radius_pos ?_⟩
    intro x hx
    rw [rmNorm,Real.sq_sqrt (FiberMetric.normSq0S_nonneg _ _ _ _)]
    have hx' := hB x hx
    simp only [pointed,RicciFlow.Noncollapsing.FlowMetricBall.rmNormSq,
      SolutionFamily.rm04,metricRm04_apply] at hx'
    exact hx'
  · refine ⟨s,hs,z,fun he => hz ?_⟩
    simp only [pointed,PointedFlowData.rmNormSq,SolutionFamily.rm04,metricRm04_apply] at he
    exact (FiberMetric.normSq0S_eq_zero_iff (F.S.metric s) z 4 _).mp he

end DimensionThree

end Paper
end AncientKRF
end
