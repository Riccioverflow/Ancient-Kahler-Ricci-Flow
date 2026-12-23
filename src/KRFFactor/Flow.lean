import KRFDescent.Solution
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Curvature.Product

/-! # The ancient flow equations descend to the two slices of a fixed product -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
namespace AncientKRF.Factor
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X]

  [SigmaCompactSpace M] [SigmaCompactSpace X]

/-- Pullback along one time-independent diffeomorphism. -/
def changeModel (P : AncientFlow J X) (e : M ≃ₘ⟮I,J⟯ X) : AncientFlow I M where
  S := ⟨fun t => pullbackMetricCross (P.S.metric t) e⟩
  complete t ht := RiemannianMetricComplete.pullbackCross _ e (P.complete t ht)
  smooth := by
    apply Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    exact Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback P.S.metric
      (Iic 0) P.smooth _ e e.contMDiff (fun t _ x v w => pullbackMetricCross_inner _ _ x v w)
  equation t ht x v w := by
    change HasDerivWithinAt (fun s => (pullbackMetricCross (P.S.metric s) e).inner x v w)
      (-2 * metricRicciAt (pullbackMetricCross (P.S.metric t) e) x (vec2 v w)) _ _
    rw [metricRicciAt_apply_eq_ricciTensor,ricciTensor_cross,← metricRicciAt_apply_eq_ricciTensor]
    exact P.equation t ht (e x) (mfderiv I J e x v) (mfderiv I J e x w)

variable {a : ℝ → SmoothRiemannianMetric I M} {b : ℝ → SmoothRiemannianMetric J X}

/-- Restrict the product flow to a fixed left slice, including the terminal time. -/
def leftFlow (R : AncientFlow (I.prod J) (M × X))
    (hs : ∀ t ≤ 0, R.S.metric t = (a t).prod (b t)) (q : X) : AncientFlow I M where
  S := ⟨a⟩
  complete t ht := by
    have hc := R.complete t ht
    rw [hs t ht] at hc
    exact hc.fst_of_prod q
  smooth := by
    apply Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    refine Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback R.S.metric
      (Iic 0) R.smooth a (fun x => (x,q))
      (contMDiff_id.prodMk contMDiff_const) ?_
    intro t ht x v w
    rw [hs t ht,mfderiv_prod_left,SmoothRiemannianMetric.prod_inner]
    change _ = (a t).inner x v w + (b t).inner q 0 0
    rw [map_zero,add_zero]
  equation t ht x v w := by
    have hd := R.equation t ht (x,q) (v,0) (w,0)
    rw [hs t ht,metricRicciAt_apply_eq_ricciTensor,ricciTensor_productMetric] at hd
    have he : ricciTensor (b t) q 0 0 = 0 := by
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl
    change HasDerivWithinAt _
      (-2 * (ricciTensor (a t) x v w + ricciTensor (b t) q 0 0)) _ _ at hd
    rw [he,add_zero,← metricRicciAt_apply_eq_ricciTensor] at hd
    refine hd.congr_of_mem ?_ ht
    intro s h
    rw [hs s h,SmoothRiemannianMetric.prod_inner]
    change (a s).inner x v w = (a s).inner x v w + (b s).inner q 0 0
    rw [map_zero,add_zero]


/-- Restrict the product flow to a fixed right slice, including the terminal time. -/
def rightFlow (R : AncientFlow (I.prod J) (M × X))
    (hs : ∀ t ≤ 0, R.S.metric t = (a t).prod (b t)) (q : M) : AncientFlow J X where
  S := ⟨b⟩
  complete t ht := by
    have hc := R.complete t ht
    rw [hs t ht] at hc
    exact hc.snd_of_prod q
  smooth := by
    apply Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    refine Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback R.S.metric
      (Iic 0) R.smooth b (fun x => (q,x))
      (contMDiff_const.prodMk contMDiff_id) ?_
    intro t ht x v w
    rw [hs t ht,mfderiv_prod_right,SmoothRiemannianMetric.prod_inner]
    change _ = (a t).inner q 0 0 + (b t).inner x v w
    rw [map_zero,zero_add]
  equation t ht x v w := by
    have hd := R.equation t ht (q,x) (0,v) (0,w)
    rw [hs t ht,metricRicciAt_apply_eq_ricciTensor,ricciTensor_productMetric] at hd
    have he : ricciTensor (a t) q 0 0 = 0 := by
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ContinuousMultilinearMap.map_coord_zero _ (0 : Fin 2) rfl
    change HasDerivWithinAt _
      (-2 * (ricciTensor (a t) q 0 0 + ricciTensor (b t) x v w)) _ _ at hd
    rw [he,zero_add,← metricRicciAt_apply_eq_ricciTensor] at hd
    refine hd.congr_of_mem ?_ ht
    intro s h
    rw [hs s h,SmoothRiemannianMetric.prod_inner]
    change (b s).inner x v w = (a s).inner q 0 0 + (b s).inner x v w
    rw [map_zero,zero_add]


end AncientKRF.Factor
end
