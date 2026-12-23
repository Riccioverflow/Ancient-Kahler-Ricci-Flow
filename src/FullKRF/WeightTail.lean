import FullKRF.FlowWeights

/-! # Uniformly small outer error in the weighted energy identity -/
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



namespace Weights
omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
variable (w : Weights F a)

def filterWeight (i : ℕ) : C^∞⟮I,M;ℝ⟯ := w.η * w.χ (i+1)

theorem compact (i : ℕ) : HasCompactSupport (w.filterWeight i : M → ℝ) :=
  product_support _ w.η (w.supp _)

def tail (K : ℝ) (i : ℕ) :=
  ((w.sets i)ᶜ : Set M).indicator (fun x => (2*w.L*K^2) * w.η x ^ 2)

theorem tail_nonneg (K : ℝ) (i : ℕ) (x : M) : 0 ≤ w.tail K i x := by
  have := w.hL
  exact Set.indicator_nonneg (fun _ _ => by positivity) _

theorem tail_integrable (K : ℝ) (i : ℕ) : Integrable (w.tail K i) w.μ :=
  (w.bound.const_mul _).indicator (w.sets.isCompact i).measurableSet.compl

theorem tail_small (K : ℝ) :
    Tendsto (fun i => ∫ x, w.tail K i x ∂w.μ) atTop (𝓝 0) := by
  let G := fun x => (2*w.L*K^2) * w.η x ^ 2
  have hG : Integrable G w.μ := w.bound.const_mul _
  have hd (i : ℕ) : ∀ᵐ x ∂w.μ, ‖w.tail K i x‖ ≤ G x := by
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (w.tail_nonneg K i x)]
    have := w.hL
    exact Set.indicator_le_self' (fun _ _ => by positivity) _
  have hl : ∀ᵐ x ∂w.μ, Tendsto (fun i => w.tail K i x) atTop (𝓝 ((fun _ => (0:ℝ)) x)) := by
    filter_upwards [] with x
    obtain ⟨n,hn⟩ := w.sets.exists_mem x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with i hi
    exact (indicator_of_notMem (notMem_compl_iff.mpr (w.sets.subset hi hn)) G).symm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence G
    (fun i => (w.tail_integrable K i).aestronglyMeasurable) hG hd hl

theorem cutoff {K r : ℝ} {t : ℝ} (ht : t ∈ Ioo a 0)
    (V : CovField I M j) (hV : ∀ x, sq (F.S.metric t) V x ≤ K^2)
    {i : ℕ} (hi : (∫ x, w.tail K i x ∂w.μ) ≤ r) :
    CutoffBound (F.S.metric t) (w.filterWeight i) (2*w.A) r V := by
  have hdom := w.dominates t ht
  have htail := w.tail_integrable K i
  refine weighted_error (F.S.metric t) (w.χ (i+1)) w.η (w.supp _) (w.grad t ht) V hV
    (htail.mono_measure hdom) ?_
    ((integral_mono_measure hdom (Eventually.of_forall (w.tail_nonneg K i)) htail).trans hi)
  intro x
  by_cases hx : x ∈ w.sets i
  · have hh : (w.χ (i+1) : M → ℝ) =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp (w.sets.subset_interior_succ i hx)] with y hy
      exact w.one _ _ hy
    rw [slope_vanish _ _ hh,mul_zero,zero_mul]
    exact w.tail_nonneg K i x
  rw [tail,indicator_of_mem (show x ∈ (w.sets i)ᶜ from hx)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (w.lip _ t ht x)
    (by positivity : 0 ≤ 2 * w.η x ^ 2)) (sq_nonneg K)).trans_eq ?_
  ring

end Weights
end Frequency

end Paper
end AncientKRF
end
