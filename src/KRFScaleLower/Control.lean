import KRFScaleLower.Slab
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CompleteInitialCurvatureControl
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
open DifferentialGeometry.RicciFlow
variable [NeZero (Module.finrank ℝ E)]

/-- If the curvature norm is at most q on one slice, then it is at most
2q up to a definite time divided by q, or up to the endpoint of existence.
The estimate includes both ends of the interval. -/
theorem AncientFlow.forward_control (hb : F.UniformCurvature) (hq : 0 < q) (hd : 0 < d)
    (hsmall : d ≤ compactCurvatureControlTime (Module.finrank ℝ E) 1)
    (hend : t+d/q ≤ 0) (hin : ∀ x, rmNorm (F.S.metric t) x ≤ q) (p : M) :
    rmNorm (F.S.metric (t+d/q)) p ≤ 2*q := by
  have ht : t ≤ 0 := (le_add_of_nonneg_right (div_pos hd hq).le).trans hend
  let G := F.zoom t hq
  obtain ⟨K,_,hK⟩ := hb
  have scaled (s : ℝ) (hs : s ∈ Icc 0 d) (x : M) :
      rmNorm (G.metric s) x ≤ q⁻¹ * K := by
    rw [show G = F.zoom t hq from rfl, F.zoom_rm]
    have he : t+s/q ≤ 0 :=
      (add_le_add_right (div_le_div_of_nonneg_right hs.2 hq.le) t).trans hend
    exact mul_le_mul_of_nonneg_left (hK _ he x) (inv_pos.mpr hq).le
  have zero (x : M) : rmNorm (G.metric 0) x ≤ 1 := by
    rw [show G = F.zoom t hq from rfl, F.zoom_rm,zero_div,add_zero,← div_eq_inv_mul,div_le_one hq]
    exact hin x
  have complete : RiemannianMetricComplete (G.metric 0) := by
    change RiemannianMetricComplete (scaleMetric q hq (F.S.metric (t+0/q)))
    rw [zero_div,add_zero]
    exact (F.complete _ ht).scaleMetric _ _
  have bounded : ∃ B : ℝ, ∀ s ∈ Icc 0 d, ∀ x : M,
      FiberMetric.normSq0S (G.metric s) x 4 (G.rm04 s x) ≤ B := by
    refine ⟨(q⁻¹*K)^2,fun s hs x => ?_⟩
    exact (rmNorm_square (G.metric s) x).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (scaled s hs x) 2)
  have init (x : M) : FiberMetric.normSq0S (G.metric 0) x 4 (G.rm04 0 x) ≤ (1:ℝ)^2 :=
    (rmNorm_square (G.metric 0) x).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (zero x) 2)
  have h := curvature_normSq_bound_from_initial_complete G (F.zoom_closed hq hd hend)
    d hd.le 1 hsmall complete (Subset.refl _) (Subset.refl _) bounded init d
    (right_mem_Icc.mpr hd.le) p
  have hs : rmNorm (G.metric d) p ^ 2 ≤ 2 * 1 ^ 2 + 1 :=
    (rmNorm_square _ _).trans_le h
  have hz : rmNorm (G.metric d) p ≤ 2 := by nlinarith
  rw [show G = F.zoom t hq from rfl, F.zoom_rm,← div_eq_inv_mul,div_le_iff₀ hq] at hz
  exact hz

end AncientKRF
