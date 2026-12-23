import FullKRF.CutoffShift
import FullKRF.FrequencyBounds

/-! # From pointwise evolution to the regularized energy inequalities -/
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
variable (g : SmoothRiemannianMetric I M) (χ : C^∞⟮I, M; ℝ⟯)


local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem W_mono (hχ : HasCompactSupport (χ : M → ℝ)) (f h : C(M,ℝ))
    (hle : ∀ x, f x ≤ h x) : W g χ hχ f ≤ W g χ hχ h :=
  MeasureTheory.integral_mono (integrable g χ hχ f.continuous) (integrable g χ hχ h.continuous)
    fun x => mul_le_mul_of_nonneg_left (hle x) (sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem mass_nonneg (T : CovField I M j) : 0 ≤ integral g χ (sq g T) :=
  integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_pos g T _)

def CutoffBound (B r : ℝ) (V : CovField I M j) : Prop :=
  ∃ e : M → ℝ, Integrable e (vol g) ∧
    (∀ x, slope g χ x * sq g V x ≤ e x) ∧
    (∫ x, e x ∂(vol g)) ≤ B * integral g χ (sq g V) + r

theorem estimate (hχ : HasCompactSupport (χ : M → ℝ)) (T : CovField I M j)
    {K B r : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (hc : CutoffBound g χ B r (metricNabla0S g T))
    {m d : M → ℝ} (cm : Continuous m) (cd : Continuous d)
    (hm : ∀ x, massRate g T x - K * sq g T x ≤ m x)
    (hd : ∀ x, d x ≤ energyRate g T x + K * (sq g T x + sq g (metricNabla0S g T) x)) :
    let H := integral g χ (sq g T) + r
    let D := integral g χ (sq g (metricNabla0S g T))
    let C := 2 + 2*B + K
    (-(C * (H+D)) ≤ integral g χ m) ∧
    ∀ p : ℝ, 0 ≤ p → integral g χ d - p * integral g χ m + 2*p*(D - p*H) ≤
      C*(D + (1+p)*H) := by
  obtain ⟨e,hi,he,h⟩ := hc
  refine regularize (mass_nonneg g χ T) (mass_nonneg g χ (metricNabla0S g T)) hK hB hr
    h ?_ ?_ (mass_green g χ hχ T hi he) (shifted_green g χ hχ T hi he)
  · have hx := W_mono g χ hχ
      (⟨_,massRate_cont g T⟩ - K • square g T) ⟨m,cm⟩ hm
    rw [map_sub,map_smul,smul_eq_mul] at hx
    exact hx
  have hx := W_mono g χ hχ ⟨d,cd⟩
    (⟨_,energyRate_cont g T⟩ + K • (square g T + square g (metricNabla0S g T))) hd
  rw [map_add,map_smul,map_add,smul_eq_mul] at hx
  exact hx

end Frequency

end Paper
end AncientKRF
end
