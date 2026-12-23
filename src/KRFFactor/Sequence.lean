import KRFFactor.Visible
import KRFFactor.Bishop

/-! # Pointed compactness from one scale of volume control

The dilation and injectivity arguments follow H03 KRFDilation.Compactness.
Here the factor need not itself be a κ-solution.
-/
noncomputable section
open Bundle Manifold Set Filter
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
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ} [NeZero n]
private local instance rank_pos : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
open DifferentialGeometry.Geometry.Metric.TensorInner
variable {a r v : ℝ}

def sequence (F : AncientFlow (𝓡 n) M) (o : M) (ht : ∀ i, 0 < T i) (ha : 0 < a) :
    PointedFlowSeq.{u} (I := 𝓡 n) where
  D := Backward.window ha
  term i := {
    M := M
    topology := inferInstance
    charted := inferInstance
    smooth := inferInstance
    sigmaCompact := inferInstance
    t2 := inferInstance
    t2TangentBundle := inferInstance
    basepoint := o
    S := F.dilate (ht i)
    isSolution := F.dilate_solution (ht i) ha
  }

omit [NeZero n] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)] in
theorem dilation_complete (F : AncientFlow (𝓡 n) M) {τ : ℝ} (ht : 0 < τ) {s : ℝ} (hs : s < 1) :
    RiemannianMetricComplete ((F.dilate ht).metric s) := by
  rw [F.dilate_metric]
  exact (F.complete _ (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hs.le))).scaleMetric _ _

omit [NeZero n] [ConnectedSpace M] in
theorem sequence_complete (F : AncientFlow (𝓡 n) M) (o : M) (ht : ∀ i, 0 < T i) (ha : 0 < a) :
    FlowMetricComplete (sequence F o ht ha) where
  complete_on i _ hs := (dilation_complete F (ht i) hs.2).complete

omit [NeZero n] [ConnectedSpace M] in
theorem sequence_bounded (hi : F.IsTypeI) (o : M) (ht : ∀ i, 0 < T i) (ha : 0 < a) :
    FlowCurvatureBoundedOnCompactWindows (sequence F o ht ha) where
  bound_on_window l b sub := by
    obtain ⟨C,hC,cap⟩ := AncientFlow.dilate_typeI hi
    by_cases hab : l ≤ b
    · have hb : b < 1 := (sub (right_mem_Icc.mpr hab)).2
      refine ⟨(C / (1-b))^2,sq_nonneg _,fun i s hs x => ?_⟩
      have h := (cap _ (ht i) s (hs.2.trans_lt hb) x).trans
        (div_le_div_of_nonneg_left hC.le (sub_pos.mpr hb) (sub_le_sub_left hs.2 1))
      have e := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [Real.sq_sqrt (FiberMetric.normSq0S_nonneg ((F.dilate (ht i)).metric s) x 4 (metricRm04At _ _))] at e
      exact e
    · exact ⟨0,le_rfl,fun _ _ hs => (hab (hs.1.trans hs.2)).elim⟩

omit [ConnectedSpace M] in
theorem sequence_inj (hi : F.IsTypeI) (o : M) (ht : ∀ i, 0 < T i) (ha : 0 < a)
    (hr : 0 < r) (hv : 0 < v)
    (hl : ∀ i, ENNReal.ofReal v ≤ vol ((F.dilate (ht i)).metric 0) o r) :
    Nonempty (FlowScaleInjectivityBound (sequence F o ht ha)) := by
  obtain ⟨C,hC,cap⟩ := AncientFlow.dilate_typeI hi
  obtain ⟨ρ,hρ,h⟩ := Bounds.exists_uniform_injectivityRadius_of_base_ball_volume.{u}
    n (NeZero.pos _) hr hv zero_lt_one hC
  refine ⟨⟨ρ,hρ,?_⟩⟩
  intro i
  let X := (sequence F o ht ha).atZero.obj i
  have h0 : (0 : ℝ) ∈ (sequence F o ht ha).D.carrier := ⟨neg_neg_of_pos ha,zero_lt_one⟩
  apply h X ((sequence_complete F o ht ha).complete_on i 0 h0)
  · exact hl i
  · intro x _
    have e := cap _ (ht i) 0 zero_lt_one x
    rw [sub_zero,div_one] at e
    exact e
  · change riemannianEDistOf ((F.dilate (ht i)).metric 0) o o < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr zero_lt_one

theorem sequence_seed (hi : F.IsTypeI) (o : M) (ht : ∀ i, 0 < T i) (ha : 0 < a)
    (hr : 0 < r) (hv : 0 < v)
    (hl : ∀ i, ENNReal.ofReal v ≤ vol ((F.dilate (ht i)).metric 0) o r) :
    ∃ c : CanonicalMetricCompactness (sequence F o ht ha).atZero,
      letI := c.compactness.limit.topology
      ConnectedSpace c.compactness.limit.M := by
  obtain ⟨hinj⟩ := sequence_inj hi o ht ha hr hv hl
  exact canonicalSeed (show (0:ℝ) ∈ Ioo (-a) 1 from ⟨neg_neg_of_pos ha,zero_lt_one⟩)
    (sequence F o ht ha) rfl (sequence_complete F o ht ha) (sequence_bounded hi o ht ha)
    hinj (fun _ => ‹ConnectedSpace M›)

end AncientKRF.Factor
end
