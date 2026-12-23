import KRFDilation

/-! # Rescaling on a closed time slab preceding a nonzero curvature value -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval

namespace AncientKRF
set_option maxHeartbeats 850000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ t q d : ℝ}

theorem AncientFlow.zoom_closed (F : AncientFlow I M) (hq : 0 < q) (hd : 0 < d)
    (hend : t+d/q ≤ 0) :
    RicciFlow.IsSolutionOn (F.zoom t hq) (RealTimeInterval.closed 0 d hd.le) := by
  have cover : ∀ s ∈ Icc (0:ℝ) d, t+s/q ≤ 0 := by
    intro s hs
    exact (add_le_add_right (div_le_div_of_nonneg_right hs.2 hq.le) t).trans hend
  apply RicciFlow.isSolutionOn_of_joint_metric (RealTimeInterval.closed 0 d hd.le)
    (uniqueDiffOn_Icc hd) (F.zoom t hq).metric (F.zoom_smooth t hq _ cover)
  intro s hs x v w
  have before : t+s/q < 0 :=
    (add_lt_add_right (div_lt_div_of_pos_right hs.2 hq) t).trans_le hend
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact (F.zoom_equation t hq before x v w).hasDerivWithinAt

omit [I.Boundaryless] in
theorem AncientFlow.zoom_rm (F : AncientFlow I M) (t : ℝ) (hq : 0 < q) (s : ℝ) (x : M) :
    rmNorm ((F.zoom t hq).metric s) x = q⁻¹ * rmNorm (F.S.metric (t+s/q)) x :=
  rmNorm_scale _ hq x

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem rmNorm_square (g : SmoothRiemannianMetric I M) (x : M) :
    rmNorm g x ^ 2 = FiberMetric.normSq0S g x 4 (metricRm04At g x) :=
  Real.sq_sqrt (FiberMetric.normSq0S_nonneg _ _ _ _)

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem rmNorm_positive (g : SmoothRiemannianMetric I M) (x : M)
    (hne : metricRm04At g x ≠ 0) : 0 < rmNorm g x := by
  apply Real.sqrt_pos.mpr
  exact lt_of_le_of_ne (FiberMetric.normSq0S_nonneg _ _ _ _)
    (fun h => hne ((FiberMetric.normSq0S_eq_zero_iff g x 4 _).mp h.symm))

end AncientKRF
