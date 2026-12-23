import FullKRF.JacobianBound
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.CompactBall

/-! # Volume comparison by a potential along minimizing rays
Adapted from DifferentialGeometry, Comparison/Volume/Bishop/CompactBall
(Apache-2.0), using a constant majorant for the Jacobian.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Multilinear.Coordinates
namespace AncientKRF.Paper
set_option maxHeartbeats 1800000

open DifferentialGeometry.Geometry.Exponential.MinimizingDomain DifferentialGeometry.Geometry.Exponential.NormalCoordinates DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

local instance CompactBall.tangentSpaceNormedAddCommGroup
    (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TangentSpace I y) x

local instance CompactBall.tangentSpaceInnerProductSpace
    (x : M) : InnerProductSpace ℝ (TangentSpace I x) :=
  Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x

private local instance segmentPolarTangentSpaceNormedSpace
    (x : M) : NormedSpace ℝ (TangentSpace I x) := inferInstance

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [RiemannianBundle (fun x : M => TangentSpace I x)] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem normal_density_le
    [(y : M) → ENorm (TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ Exponential.expDomain (I := I) g p)
    (hmin : ENNReal.ofReal (Real.sqrt (g.inner p x x)) ≤
      riemannianEDist I p (Exponential.expMap (I := I) g p (show TangentSpace I p from x)))
    (K₀ : ℝ) (hK₀ : 0 ≤ K₀) (W : ℝ → ℝ)
    (hw : ∀ t ∈ Ioo 0 1, |W t| ≤ K₀ ∧ ∃ z : ℝ, HasDerivAt W z t ∧
      let γ := Exponential.radialCurve (I := I) g p x
      0 ≤ ricciTensor g (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) + z) :
    curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
        (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (normalBasis (I := I) g p i)) 1 ≤
      Real.exp (2*K₀) := by
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := normalBasis (I := I) g p
  let C : ℝ := |(chartModelBasis E).det B|
  have hnormal0 : curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 = 1 := by
    have hG : curveGram (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 = 1 := by
      ext i j
      exact normalBasis_inner g p i j
    simp only [curveDensity, hG, Matrix.det_one, Real.sqrt_one]
  have hC : C * DifferentialGeometry.Analysis.Integration.Measure.Parametric.paramDensity (I := I) g
      (fun v : E => Exponential.expMap (I := I) g p (show TangentSpace I p from v)) 0 = 1 := by
    rw [Exponential.paramDensity_expMap_zero]
    have hchange := Comparison.Variation.Jacobi.curveDensity_recomb (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from chartModelBasis E i)
      (fun i (_ : ℝ) => show TangentSpace I p from B i) 0
      ((chartModelBasis E).toMatrix B) (fun i => by
        change B i = ∑ j, ((chartModelBasis E).toMatrix B) j i • chartModelBasis E j
        simpa only [Module.Basis.toMatrix_apply] using
          ((chartModelBasis E).sum_repr (B i)).symm)
    rw [hnormal0] at hchange
    exact hchange.symm
  have hbound := jacobian_bound g p x hx K₀ hK₀
    (fun _ ht => Exponential.ConjugatePoint.injective_mfderiv_expMap_of_le_riemannianEDist
      (I := I) g hEnorm p x hx hmin ⟨ht.1.le, ht.2⟩) W hw
  change curveDensity (I := I) g (Exponential.radialCurve (I := I) g p x)
    (fun i => Exponential.Variation.radialJacobiField (I := I) g p x (B i)) 1 ≤ _
  rw [Exponential.curveDensity_radialJacobiField_basis g p x hx (chartModelBasis E) B,
    ← Exponential.paramDensity_expMap_eq_curveDensity g p x hx]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq
    (by rw [← mul_assoc, hC, one_mul])

omit [T2Space (TangentBundle I M)] in
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem volume_le_of_potential
    [NeZero (Module.finrank ℝ E)]
    [PseudoEMetricSpace M]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {R K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R)))
    (hW : ∀ x : E, (show TangentSpace I p from x) ∈ extendibleMinimizingDomain (I := I) g p →
      Real.sqrt (g.inner p x x) < R → ∃ W : ℝ → ℝ, ∀ t ∈ Ioo 0 1, |W t| ≤ K₀ ∧ ∃ z : ℝ, HasDerivAt W z t ∧
      let γ := Exponential.radialCurve (I := I) g p x
      0 ≤ ricciTensor g (γ t) (curveVelocity (I := I) γ t) (curveVelocity (I := I) γ t) + z) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I p y < ENNReal.ofReal R} ≤
      ENNReal.ofReal (Real.exp (2*K₀)) *
        (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (Metric.ball 0 R) := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : F ≃L[ℝ] E := euclideanNormalFrame (I := I) g p
  let K : Set E := extendibleMinimizingDomain (I := I) g p ∩ Segment.Domain.gBall (I := I) g p R
  let Dn : F → ℝ := fun w => curveDensity (I := I) g
    (Exponential.radialCurve (I := I) g p (L w))
    (fun i => Exponential.Variation.radialJacobiField (I := I) g p (L w) (normalBasis (I := I) g p i)) 1
  let Dh : F → ENNReal := fun _ => ENNReal.ofReal (Real.exp (2*K₀))
  have hsqrt (w : F) : Real.sqrt (g.inner p (L w) (L w)) = ‖w‖ := by
    with_unfolding_all exact euclideanNormalFrame_sqrt g p w
  have hK : MeasurableSet K :=
    (measurableSet_extendibleMinimizingDomain g hEnorm p).inter
      (Segment.Domain.measurableSet_gBall g p R)
  have hpreK : MeasurableSet (L ⁻¹' K) := hK.preimage L.continuous.measurable
  have hball : L ⁻¹' K ⊆ Metric.ball (0 : F) R := by
    intro w hw
    have hb := hw.2
    change Real.sqrt (g.inner p (L w) (L w)) < R at hb
    simpa only [hsqrt, Metric.mem_ball, dist_zero_right] using hb
  have hpoint (w : F) (hw : w ∈ L ⁻¹' K) : ENNReal.ofReal (Dn w) ≤ Dh w := by
    have hmin := Basic.extendibleMinimizingDomain_subset_minimizingDomain g hEnorm p hw.1
    obtain ⟨W,hw'⟩ := hW (L w) hw.1 hw.2
    exact ENNReal.ofReal_le_ofReal (normal_density_le g hEnorm p (L w)
      (Basic.minimizingDomain_subset_expDomain g p hmin) hmin.le K₀ hK₀ W hw')
  calc
    _ = ∫⁻ w in L ⁻¹' K, ENNReal.ofReal (Dn w) ∂(volume : Measure F) :=
      riemannianVolumeMeasure_ball_eq_lintegral_curveDensity_euclideanNormalFrame
        g hEnorm p R hcpt
    _ ≤ ∫⁻ w in L ⁻¹' K, Dh w ∂(volume : Measure F) :=
      setLIntegral_mono' hpreK hpoint
    _ ≤ ∫⁻ w in Metric.ball (0 : F) R, Dh w ∂(volume : Measure F) :=
      lintegral_mono_set hball
    _ = _ := by rw [setLIntegral_const]

end AncientKRF.Paper
end
