import KRFRank.EntropyTest

/-! # The deviation of scalar curvature from its integral mean -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


def deviation (g : SmoothRiemannianMetric I M) (x : M) : ℝ :=
  metricScalarAt g x - meanScalarCurvature g

omit [I.Boundaryless] in
theorem deviation_smooth (g : SmoothRiemannianMetric I M) : Smooth (deviation g) :=
  (metricScalar_smooth g).sub contMDiff_const

omit [I.Boundaryless] in
theorem deviation_integral [Nonempty M] (g : SmoothRiemannianMetric I M) :
    (∫ x, deviation g x ∂μg g) = 0 := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi := int_of_cont g (metricScalar_smooth g).continuous
  unfold deviation
  rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul]
  change totalScalarCurvature g - surfaceArea g * meanScalarCurvature g = 0
  have hp := surfaceArea_pos g
  rw [meanScalarCurvature]
  field_simp
  ring

omit [I.Boundaryless] in
theorem variance_pos (hn : ¬ ∀ x y, metricScalarAt g x = metricScalarAt g y) :
    0 < ∫ x, deviation g x ^ 2 ∂μg g := by
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc := (deviation_smooth g).continuous.pow 2
  have hn' (x : M) : 0 ≤ deviation g x ^ 2 := sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg hn') ?_
  intro he
  have h := DifferentialGeometry.Analysis.eq_zero_of_integral_eq_zero_of_continuous_nonneg
    (μg g) hc hn' (int_of_cont g hc) he.symm
  have hz (x) : metricScalarAt g x = meanScalarCurvature g := by
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (show deviation g x ^ 2 = 0 from congrFun h x))
  exact hn fun x y => (hz x).trans (hz y).symm

theorem small_variation {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {q : X → ℝ} (hq : Continuous q) {Y : ℝ} (hY : 0 < Y) (C : ℝ) :
    ∃ a : ℝ, (∀ x, 0 < 1 + a * q x) ∧ 2 * a * Y + a^2 * C < 0 := by
  obtain ⟨K,hK⟩ := isCompact_range hq |>.bddAbove
  have hu : ∀ᶠ a : ℝ in 𝓝[<] (0:ℝ), 0 < 1 + a * K := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact (show Continuous (fun a : ℝ => 1 + a * K) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by norm_num))
  have hv : ∀ᶠ a : ℝ in 𝓝[<] (0:ℝ), 0 < 2*Y + a * C := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact (show Continuous (fun a : ℝ => 2*Y + a * C) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by dsimp; linarith))
  have hw : ∀ᶠ a : ℝ in 𝓝[<] (0:ℝ), a < 0 := self_mem_nhdsWithin
  obtain ⟨a,ha,hu',hv'⟩ := (hw.and (hu.and hv)).exists
  change a < 0 at ha
  refine ⟨a,fun x => ?_,?_⟩
  · have h := mul_le_mul_of_nonpos_left (hK (mem_range_self x)) ha.le
    linarith only [h,hu']
  linarith only [mul_neg_of_neg_of_pos ha hv']

end AncientKRF.EntropyRigidity
end
