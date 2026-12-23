import FullKRF.CutoffFlux

/-! # Testing the weighted Green identity with the Laplacian plus a scalar multiple -/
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
variable (hχ : HasCompactSupport (χ : M → ℝ))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem massRate_cont (T : CovField I M j) : Continuous (massRate g T) :=
  continuous_const.mul (pair_cont g (roughLap0SField g T) T)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem energyRate_cont (T : CovField I M j) : Continuous (energyRate g T) :=
  continuous_const.mul (pair_cont g (metricNabla0S g (roughLap0SField g T)) (metricNabla0S g T))

def square (T : CovField I M j) : C(M,ℝ) := ⟨sq g T,sq_cont g T⟩
def prodC (T U : CovField I M j) : C(M,ℝ) := ⟨pair g T U,pair_cont g T U⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem shift (T : CovField I M j) (p : ℝ) :
    let Y := roughLap0SField g T + p • T
    let V := metricNabla0S g T
    prodC g (roughLap0SField g T) Y + prodC g (metricNabla0S g Y) V - square g Y =
      prodC g (metricNabla0S g (roughLap0SField g T)) V -
        p • prodC g (roughLap0SField g T) T + p • (square g V - p • square g T) := by
  dsimp only
  rw [metricNabla0S_add,metricNabla0S_smul]
  ext x
  let L := roughLap0SField g T
  let V := metricNabla0S g T
  change inner0S g x j (L x) (L x + p • T x) +
      inner0S g x (j+1) (metricNabla0S g L x + p • V x) (V x) -
      normSq0S g x j (L x + p • T x) =
    inner0S g x (j+1) (metricNabla0S g L x) (V x) -
      p * inner0S g x j (L x) (T x) +
        p * (normSq0S g x (j+1) (V x) - p * normSq0S g x j (T x))
  simp only [normSq0S_eq_inner,inner0S_add_left,inner0S_add_right,
    inner0S_smul_left,inner0S_smul_right]
  rw [inner0S_symm g x (T x) (L x)]
  ring

include hχ

theorem mass_green (T : CovField I M j) {e : M → ℝ}
    (hi : Integrable e (vol g)) (he : ∀ x, slope g χ x * sq g (metricNabla0S g T) x ≤ e x) :
    -2 * (integral g χ (sq g T) + integral g χ (sq g (metricNabla0S g T)) +
      ∫ x, e x ∂(vol g)) ≤ integral g χ (massRate g T) := by
  have h := (abs_le.mp (weighted_green g χ hχ T (metricNabla0S g T) hi he)).1
  have heq : integral g χ (massRate g T) =
      2 * integral g χ (pair g (covDiv0SField g (metricNabla0S g T)) T) := by
    unfold integral massRate pair
    simp_rw [mul_left_comm _ (2:ℝ),MeasureTheory.integral_const_mul]
    rfl
  have hid (V : CovField I M (j+1)) : pair g V V = sq g V := by
    funext x
    exact (normSq0S_eq_inner _ _ _ _).symm
  rw [hid] at h
  linarith only [h,heq]

theorem shifted_green (T : CovField I M j) {e : M → ℝ}
    (hi : Integrable e (vol g)) (he : ∀ x, slope g χ x * sq g (metricNabla0S g T) x ≤ e x)
    (p : ℝ) :
    integral g χ (energyRate g T) - p * integral g χ (massRate g T) +
      2*p*(integral g χ (sq g (metricNabla0S g T)) - p*integral g χ (sq g T)) ≤
      2 * ∫ x, e x ∂(vol g) := by
  let L := roughLap0SField g T
  let V := metricNabla0S g T
  let Y := L + p • T
  have h := (abs_le.mp (weighted_green g χ hχ Y V hi he)).2
  have hu : W g χ hχ (prodC g L Y + prodC g (metricNabla0S g Y) V - square g Y) ≤
      ∫ x, e x ∂(vol g) := by
    rw [map_sub,map_add,sub_le_iff_le_add,add_comm (∫ x, e x ∂(vol g))]
    exact h
  rw [shift g T p,map_add,map_sub,map_smul,map_smul,map_sub,map_smul] at hu
  simp only [smul_eq_mul] at hu
  have hmr : integral g χ (massRate g T) = 2 * W g χ hχ (prodC g L T) := by
    unfold integral massRate
    simp_rw [mul_left_comm _ (2:ℝ),MeasureTheory.integral_const_mul]
    rfl
  have her : integral g χ (energyRate g T) =
      2 * W g χ hχ (prodC g (metricNabla0S g L) V) := by
    unfold integral energyRate
    simp_rw [mul_left_comm _ (2:ℝ),MeasureTheory.integral_const_mul]
    rfl
  rw [hmr,her]
  change _ - _ + 2*p*(W g χ hχ (square g V) - p * W g χ hχ (square g T)) ≤ _
  linarith only [hu]

end Frequency

end Paper
end AncientKRF
end
