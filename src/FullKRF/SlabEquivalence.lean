import FullKRF.FlowFrequency
import FullKRF.RicNonneg

/-! # Compare all metrics on a fixed backward interval with its initial metric -/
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


omit [NeZero (Module.finrank ℝ E)] in
theorem slab_equivalence (hn : RealPropagation.Nonneg F) {K a : ℝ}
    (h : Bounds F K) (ha : a < 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ Ioo a 0, ∀ x, ∀ v : TangentSpace I x,
      L⁻¹ * (F.S.metric a).inner x v v ≤ (F.S.metric t).inner x v v ∧
      (F.S.metric t).inner x v v ≤ L * (F.S.metric a).inner x v v := by
  have hK := h.nonneg
  have hL : 1 ≤ Real.exp (2*K*(0-a)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (sub_nonneg.mpr ha.le))
  refine ⟨_,hL,?_⟩
  intro t ht x v
  let f := fun r => (F.S.metric r).inner x v v
  have hc : ContinuousOn f (Icc a t) :=
    (F.onPast.smoothMetric.coeff_cont x v v).mono fun _ hr => hr.2.trans ht.2.le
  have hd (r : ℝ) (hr : r ∈ Ioo a t) :
      HasDerivAt f (-2 * metricRicciAt (F.S.metric r) x (vec2 v v)) r :=
    (F.equation r (hr.2.trans ht.2).le x v v).hasDerivAt (Iic_mem_nhds (hr.2.trans ht.2))
  have hp : 0 ≤ f a := metric_inner_self_nonneg _ _ _
  constructor
  · have hh := exp_bound (y := fun s => -f s) (c := -(2*K)) ht.1.le hc.neg (by
      intro r hr
      refine ⟨_,(hd r hr).neg,?_⟩
      have hs := hr.2.trans ht.2
      have hu := (hn r hs.le x).diag v
      have hv := (le_abs_self (F.S.scalar r x)).trans (h.scalar r hs x)
      have hb : ricciTensor (F.S.metric r) x v v ≤ K * f r :=
        hu.trans (mul_le_mul_of_nonneg_right hv (metric_inner_self_nonneg _ _ _))
      rw [metricRicciAt_apply_eq_ricciTensor]
      linarith only [hb])
    change -f t ≤ -f a * Real.exp (-(2*K) * (t-a)) at hh
    rw [neg_mul (f a),neg_le_neg_iff] at hh
    rw [← Real.exp_neg,mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp) hh
    nlinarith [ht.2]
  have hh := exp_bound (y := f) (c := 0) ht.1.le hc (by
    intro r hr
    refine ⟨_,hd r hr,?_⟩
    linarith only [hn r (hr.2.trans ht.2).le x v])
  simpa using (show f t ≤ f a * Real.exp (0*(t-a)) from hh).trans
    (show f a * Real.exp (0*(t-a)) ≤ Real.exp (2*K*(0-a)) * f a by
      simpa using le_mul_of_one_le_left hp hL)

end Frequency

end Paper
end AncientKRF
end
