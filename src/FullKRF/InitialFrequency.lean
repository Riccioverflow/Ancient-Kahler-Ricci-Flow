import FullKRF.WeightTail

/-! # Initial weighted energy and a lower bound detecting any nonzero curvature derivative -/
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
variable {F : AncientFlow I M} {a : ℝ}

open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g



open DifferentialGeometry.Geometry.Metric.Family (nablaKRm04Field)
namespace Weights
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
variable (w : Weights F a)

theorem initial_upper {K : ℝ} (ha : a < 0) (hK : Bounds F K) (i : ℕ) :
    energy F (w.filterWeight i) 2 a ≤
      ∫ x, K^2 * w.η x ^ 2 ∂(vol (F.S.metric a)) := by
  have hi := integrable (F.S.metric a) _ (w.compact i)
    (sq_cont (F.S.metric a) (nablaKRm04Field F.S a 2))
  refine MeasureTheory.integral_mono hi (w.initial.const_mul (K^2)) ?_
  intro x
  have hx : w.χ (i+1) x ^ 2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (w.size (i+1) x) 2
  have hs : sq (F.S.metric a) (nablaKRm04Field F.S a 2) x ≤ K^2 :=
    (Real.sqrt_le_iff.mp (hK.second a ha x)).2
  change (w.η x * w.χ (i+1) x)^2 * sq (F.S.metric a) (nablaKRm04Field F.S a 2) x ≤ K^2 * w.η x ^ 2
  rw [mul_pow,mul_comm (K^2)]
  exact mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) hx) hs (sq_pos _ _ _) (sq_nonneg _)

theorem initial_lower {p : M} (hp : nablaKRm04Field F.S a 1 p ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, A ≤ energy F (w.filterWeight i) 1 a := by
  let g := F.S.metric a
  let T := nablaKRm04Field F.S a 1
  let μ := vol g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨n,hn⟩ := w.sets.exists_mem p
  let f : M → ℝ := fun x => (w.filterWeight n x)^2 * sq g T x
  have hf : Continuous f := ((w.filterWeight n).contMDiff.continuous.pow 2).mul (sq_cont g T)
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.mono (w.compact n)
    intro x hx hz
    apply hx
    simp [f,hz]
  have hp' : sq g T p ≠ 0 := fun h => hp ((normSq0S_eq_zero_iff _ _ _ _).mp h)
  have hfp : f p ≠ 0 := by
    change (w.η p * w.χ (n+1) p)^2 * sq g T p ≠ 0
    rw [w.one _ _ (w.sets.subset_succ _ hn),mul_one]
    exact mul_ne_zero (pow_ne_zero _ (w.pos _).ne') hp'
  have h0 : 0 < ∫ x, f x ∂μ := hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs
    (fun x => mul_nonneg (sq_nonneg _) (sq_pos _ _ _)) hfp
  refine ⟨_,h0,?_⟩
  obtain ⟨N,hN⟩ := w.sets.exists_superset_of_isCompact hs
  filter_upwards [eventually_ge_atTop N] with i hi
  refine MeasureTheory.integral_mono (hf.integrable_of_hasCompactSupport hs)
    (integrable g _ (w.compact i) (sq_cont g T)) ?_
  intro x
  change f x ≤ (w.η x * w.χ (i+1) x)^2 * sq g T x
  by_cases hx : x ∈ tsupport f
  · rw [w.one _ _ (w.sets.subset (show N ≤ i+1 by omega) (hN hx)),mul_one]
    have hle : w.χ (n+1) x ^ 2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (w.size (n+1) x) 2
    change (w.η x * w.χ (n+1) x)^2 * sq g T x ≤ _
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hle) (sq_pos _ _ _)
  rw [image_eq_zero_of_notMem_tsupport hx]
  exact mul_nonneg (sq_nonneg _) (sq_pos _ _ _)

end Weights
end Frequency

end Paper
end AncientKRF
end
