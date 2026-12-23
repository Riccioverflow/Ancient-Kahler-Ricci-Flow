import KRFSelection.Second
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.CompleteGlobal
import DifferentialGeometry.Geometry.Metric.Family.RicciTowerTrace
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # A uniform first derivative estimate at the moving centers. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.TimeInterval
open FiberMetric Curvature.Bounds

namespace AncientKRF
namespace Slope
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}
  {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}

local notation "N" => Module.finrank ℝ E

theorem uniform_rm (h : EternalKappaSolution S J κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t x,
      Real.sqrt (nablaKRm04NormSqIntrinsic S 1 t x) ≤ B := by
  obtain ⟨K,hK,hb⟩ := h.bounded
  have hk : 0 < K+1 := by linarith
  have hn := shiCompleteGlobalBound_nonneg N 1
  refine ⟨shiCompleteGlobalBound N 1 * (K+1) * (1 + Real.sqrt (K+1)) ^ 1, by positivity, ?_⟩
  intro t x
  let W := RealTimeInterval.closedOpen (t-2) (t+1) (by linarith : t-2 < t+1)
  have hs : IsSolutionOn S W := isSolutionOn_timeRestrict h.solution
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
  have hc : ∀ s ∈ Icc (t-1) t, ∀ y, nablaKRm04NormSqIntrinsic S 0 s y ≤ (K+1)^2 := by
    intro s _ y
    have p := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hb s y).trans (lt_add_one K).le) 2
    rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at p
    exact p
  have H := shi_positive_slab_of_solution S hs (a₀ := t-1) (a := t) (b := t)
    (by linarith) (by linarith) (lt_add_one t) hk (h.complete _) hc 1 t ⟨le_rfl,le_rfl⟩ x
  rw [show t-(t-1) = 1 by ring, Real.sqrt_one, div_one] at H
  exact H

theorem uniform_ric (h : EternalKappaSolution S J κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, Real.sqrt (normSq0S (S.metric t) x 3
      (ricCovTower (S.metric t) (S.metric t) 1 x)) ≤ C := by
  obtain ⟨B,hb,H⟩ := uniform_rm h
  refine ⟨Real.sqrt ((N:ℝ)^5) * B,by positivity,fun t x => ?_⟩
  have u := Real.sqrt_le_sqrt (ricTower_normSq_le S t 1 x)
  rw [Real.sqrt_mul (by positivity)] at u
  exact u.trans (mul_le_mul_of_nonneg_left (H t x) (Real.sqrt_nonneg _))

end Slope
end AncientKRF
