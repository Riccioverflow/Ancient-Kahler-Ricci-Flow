import FullKRF.JetControl
import FullKRF.InitialFrequency

/-! # Backward preservation of parallel curvature on a complete bounded ancient flow -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic (towerReactionSum)
namespace AncientKRF
namespace Paper
namespace Frequency

set_option maxHeartbeats 1850000
set_option backward.isDefEq.respectTransparency false


open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Metric.TensorInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [I.Boundaryless] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]
variable {j : ℕ}
variable (F : AncientFlow I M) (χ : C^∞⟮I, M; ℝ⟯)

open DifferentialGeometry.Analysis.Integration.Measure.Family
local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g


open DifferentialGeometry.Geometry.Metric.Family (nablaKRm04Field)

/-- The time-zero condition on the curvature derivative propagates to every
earlier slice. No decay at spatial infinity is required. -/
theorem parallel_past [ConnectedSpace M] (hn : RealPropagation.Nonneg F)
    (hu : F.UniformCurvature) (hz : ∀ x, nablaKRm04Field F.S 0 1 x = 0)
    {a : ℝ} (ha : a < 0) (x : M) : nablaKRm04Field F.S a 1 x = 0 := by
  by_contra hx
  obtain ⟨K,hK⟩ := bounds F hu
  obtain ⟨w⟩ := weights x ha hn hK
  obtain ⟨A,hA,hl⟩ := w.initial_lower hx
  let B := ∫ y, K^2 * w.η y ^ 2 ∂(vol (F.S.metric a))
  have hb := w.hA
  apply obstruction (C := cost (Module.finrank ℝ E) K (2*w.A)) (B := B) ha.le hA
  intro ε hε
  have hr : 0 < ε/2 := by positivity
  obtain ⟨i,hi,hj⟩ := (hl.and ((w.tail_small K).eventually (gt_mem_nhds hr))).exists
  have hc (t : ℝ) (ht : t ∈ Ioo a 0) :
      CutoffBound (F.S.metric t) (w.filterWeight i) (2*w.A) (ε/2)
        (nablaKRm04Field F.S t 2) :=
    w.cutoff ht _ (fun p => (Real.sqrt_le_iff.mp (hK.second t ht.2 p)).2) hj.le
  refine ⟨_,_,flow_estimates F _ hK (by positivity) hr (w.compact i) hc,
    hi.trans (le_add_of_nonneg_right hr.le),w.initial_upper ha hK i,?_⟩
  have h0 : energy F (w.filterWeight i) 1 0 = 0 := by
    have hzero (p : M) : nablaKRm04NormSqIntrinsic F.S 1 0 p = 0 :=
      (normSq0S_eq_zero_iff (F.S.metric 0) p 5 _).mpr (hz p)
    simp only [energy,integral,hzero,mul_zero,integral_zero]
  rw [h0,zero_add]
  exact half_lt_self hε

end Frequency

end Paper
end AncientKRF
end
