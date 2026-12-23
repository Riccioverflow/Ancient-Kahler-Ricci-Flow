import FullKRF.JetRates
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.IntegrationByParts
import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.CovariantSlotNorm

/-! # Compactly supported energy pairings for covariant tensors -/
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


def sq (T : CovField I M j) (x : M) : ℝ := normSq0S g x j (T x)

def pair (T U : CovField I M j) (x : M) : ℝ := inner0S g x j (T x) (U x)

def slope (x : M) : ℝ :=
  normSq0S g x 1 (Cotangent.dualToCotangent (I := I)
    (mvfderiv (I := I) (χ : M → ℝ) x).toLinearMap)

def integral (f : M → ℝ) : ℝ := ∫ x, χ x ^ 2 * f x ∂(riemannianVolumeMeasure (I := I) (M := M) g)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem sq_pos (T : CovField I M j) (x : M) : 0 ≤ sq g T x := normSq0S_nonneg _ _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem slope_pos (x : M) : 0 ≤ slope g χ x := normSq0S_nonneg _ _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem sq_cont (T : CovField I M j) : Continuous (sq g T) := normSq0S_cont g T

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem pair_cont (T U : CovField I M j) : Continuous (pair g T U) := by
  have he : pair g T U = fun x => (sq g (T+U) x - sq g T x - sq g U x) * (1/2 : ℝ) := by
    funext x
    change inner0S g x j (T x) (U x) =
      (normSq0S g x j (T x + U x) - normSq0S g x j (T x) - normSq0S g x j (U x)) * _
    rw [normSq0S_add]
    ring
  rw [he]
  exact (((sq_cont g (T+U)).sub (sq_cont g T)).sub (sq_cont g U)).mul continuous_const

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem integrable (hχ : HasCompactSupport (χ : M → ℝ)) {f : M → ℝ}
    (hf : Continuous f) :
    Integrable (fun x => χ x ^ 2 * f x) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  apply DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure (I := I) (M := M) g
    ((χ.contMDiff.continuous.pow 2).mul hf)
  apply HasCompactSupport.mono hχ
  intro x hx hzero
  apply hx
  simp [hzero]

def W (hχ : HasCompactSupport (χ : M → ℝ)) : C(M,ℝ) →ₗ[ℝ] ℝ where
  toFun f := integral g χ f
  map_add' f h := by
    unfold integral
    simp only [ContinuousMap.add_apply,mul_add]
    exact MeasureTheory.integral_add (integrable g χ hχ f.continuous)
      (integrable g χ hχ h.continuous)
  map_smul' r f := by
    unfold integral
    simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ r,MeasureTheory.integral_const_mul]

end Frequency

end Paper
end AncientKRF
end
