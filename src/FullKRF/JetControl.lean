import FullKRF.FlowFrequency
import KRFShrinker.ScalarScale
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-! # Uniform control of the coefficients in the backward comparison -/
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


open DifferentialGeometry.Analysis.TimeInterval

/-- The positive-time Shi estimate is applied on translated unit intervals. -/
theorem bounds (h : F.UniformCurvature) : ∃ K, Bounds F K := by
  obtain ⟨A,hA,hA'⟩ := h
  let R := A+1
  have hR : 0 < R := by unfold R; positivity
  let T := shiCompleteGlobalBound (Module.finrank ℝ E) 2 * R * (1 + Real.sqrt R) ^ 2
  let U := (Module.finrank ℝ E : ℝ)^2 * R
  let K := max R (max T U)
  have hc (t : ℝ) (ht : t ≤ 0) (x : M) : rmNorm (F.S.metric t) x ≤ R :=
    (hA' t ht x).trans (by unfold R; linarith)
  have hr : R ≤ K := le_max_left _ _
  refine ⟨K,hR.le.trans hr,?_,?_,?_⟩
  · intro t ht x
    have hu : U ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    exact (scalar_abs_le_rm (F.S.metric t) x).trans
      ((mul_le_mul_of_nonneg_left (hc t ht.le x) (sq_nonneg _)).trans hu)
  · intro t ht x
    exact (hc t ht.le x).trans hr
  intro t ht x
  let W := RealTimeInterval.closedOpen (t-2) 0 (by linarith : t-2 < 0)
  have hS : IsSolutionOn F.S W := isSolutionOn_timeRestrict F.onPast
    (fun _ hs => hs.2.le) (fun _ hs => hs.2)
  have hcurv : ∀ s ∈ Icc (t-1) t, ∀ y : M,
      nablaKRm04NormSqIntrinsic F.S 0 s y ≤ R^2 := by
    intro s hs y
    exact (Real.sqrt_le_iff.mp (hc s (hs.2.trans ht.le) y)).2
  have hh := shi_positive_slab_of_solution F.S hS (a₀ := t-1) (a := t) (b := t)
    (by linarith) (by linarith) ht hR (F.complete (t-1) (by linarith)) hcurv
    2 t ⟨le_rfl,le_rfl⟩ x
  rw [show t-(t-1) = 1 by ring,Real.sqrt_one,div_one] at hh
  exact hh.trans (show T ≤ K from (le_max_left _ _).trans (le_max_right _ _))

end Frequency

end Paper
end AncientKRF
end
