import FullKRF.ShrinkRay
import FullKRF.VolumeRay

/-! # Uniform upper volume bound at a potential minimum -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport
namespace AncientKRF.Paper
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Exponential.MinimizingDomain
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open MeasureTheory

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def upperBall (n : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (2 * ((R + Real.sqrt (2*(n:ℝ))) * R))) *
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.ball 0 R)

theorem upperBall_finite (n : ℕ) (R : ℝ) : upperBall n R ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem volume_at_min {g : SmoothRiemannianMetric I M} {f : C^∞⟮I,M;ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    {p : M} (hp : IsMinOn (⇑f) univ p) {R : ℝ} (hR : 0 < R) :
    riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p R) ≤
      upperBall (Module.finrank ℝ E) R := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let _ : CompleteSpace M := h.1.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hc : IsCompact (Metric.closedEBall p (ENNReal.ofReal R)) := by
    convert h.1.closedEBall_isCompact p R using 1
    ext y
    rw [Metric.mem_closedEBall,edist_comm]
    rfl
  refine volume_le_of_potential g hEnorm p
    (K₀ := (R + Real.sqrt (2*(Module.finrank ℝ E : ℝ))) * R) (by positivity) hc ?_
  intro x hx hxR
  let γ := radialCurve (I := I) g p x
  have he : γ = intrinsicGeodesic g hEnorm p x :=
    Intrinsic.radialCurve_eq_intrinsicGeodesic g hEnorm p x
  have hs : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ := by
    rw [he]
    exact intrinsicGeodesic_contMDiff g hEnorm p x
  have hg : Geodesic.Equation.IsGeodesic (I := I) g γ := by
    rw [he]
    exact intrinsicGeodesic_isGeodesic g hEnorm p x
  refine ⟨deriv ((⇑f) ∘ γ),?_⟩
  intro t ht
  have hv : g.inner (γ t) (curveVelocity (I := I) γ t)
      (curveVelocity (I := I) γ t) = g.inner p x x := by
    rw [he]
    exact intrinsicGeodesic_speedSq_eq g hEnorm p x t
  refine potential_on_geodesic h hp hR hs hg (t := t) ?_ (by rw [hv]; exact hxR.le)
  have hraw : (1 : ℝ) • x ∈ extendibleMinimizingDomain (I := I) g p := by
    simpa only [one_smul] using hx
  have hrawt := Basic.smul_mem_extendibleMinimizingDomain_of_pos_of_le
    g p ht.1 ht.2.le hraw
  have hmint := Basic.extendibleMinimizingDomain_subset_minimizingDomain g hEnorm p hrawt
  change ENNReal.ofReal (Real.sqrt (g.inner p (t • x) (t • x))) =
    riemannianEDistOf g p (γ t) at hmint
  rw [← hmint,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hscale : Real.sqrt (g.inner p (t • x) (t • x)) =
      t * Real.sqrt (g.inner p x x) := by
    with_unfolding_all exact sqrt_gInner_smul_self g p ht.1.le x
  rw [hscale]
  exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2.le).trans hxR.le

end AncientKRF.Paper
end
