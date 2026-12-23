import FullKRF.FlowFrequency
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.BoundedDensity

/-! # Separate the logarithmic gradient of a weight from its vanishing outer tail -/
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

open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local notation "vol" g:arg => riemannianVolumeMeasure (I := I) (M := M) g
variable (η : C^∞⟮I, M; ℝ⟯)


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
theorem slope_vanish {x : M} (h : (χ : M → ℝ) =ᶠ[𝓝 x] fun _ => (1:ℝ)) :
    slope g χ x = 0 := by
  have hd : mvfderiv (I := I) (χ : M → ℝ) x = 0 := by
    ext v
    rw [mvfderiv_real_eq_mfderiv (I := I),h.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ)),mfderiv_const]
    rfl
  apply (normSq0S_eq_zero_iff _ _ _ _).mpr
  rw [hd]
  ext v
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem product_support (hχ : HasCompactSupport (χ : M → ℝ)) :
    HasCompactSupport ((η*χ : C^∞⟮I,M;ℝ⟯) : M → ℝ) := by
  apply HasCompactSupport.mono hχ
  intro x hx hzero
  apply hx
  change η x * χ x = 0
  rw [hzero,mul_zero]

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] in
theorem weighted_error {A K r : ℝ} (hχ : HasCompactSupport (χ : M → ℝ))
    (hη : ∀ x, slope g η x ≤ A * η x ^ 2)
    (V : CovField I M j) (hV : ∀ x, sq g V x ≤ K^2)
    {e : M → ℝ} (hi : Integrable e (vol g)) (he : ∀ x, 2 * η x ^ 2 * slope g χ x * K^2 ≤ e x)
    (hr : (∫ x, e x ∂(vol g)) ≤ r) :
    CutoffBound g (η*χ) (2*A) r V := by
  let f := fun x => (η x * χ x)^2 * sq g V x
  have hf : Integrable f (vol g) := integrable g _ (product_support χ η hχ) (sq_cont g V)
  refine ⟨fun x => 2*A*f x + e x,(hf.const_mul _).add hi,?_,?_⟩
  · intro x
    have hp : slope g (η*χ) x ≤ 2 * η x ^ 2 * slope g χ x + 2 * χ x ^ 2 * slope g η x :=
      normSq0S_differential1FormFun_mul_le g
        (η.contMDiff.mdifferentiable (by simp) x) (χ.contMDiff.mdifferentiable (by simp) x)
    have hx := mul_le_mul_of_nonneg_right hp (sq_pos g V x)
    have hy := mul_le_mul_of_nonneg_left (hη x)
      (mul_nonneg (show 0 ≤ 2 * χ x ^ 2 by positivity) (sq_pos g V x))
    have hz := mul_le_mul_of_nonneg_left (hV x)
      (mul_nonneg (show 0 ≤ 2 * η x ^ 2 by positivity) (slope_pos g χ x))
    unfold f
    linarith only [hx,hy,hz,he x]
  rw [MeasureTheory.integral_add (hf.const_mul _) hi,MeasureTheory.integral_const_mul]
  exact add_le_add le_rfl hr

end Frequency

end Paper
end AncientKRF
end
