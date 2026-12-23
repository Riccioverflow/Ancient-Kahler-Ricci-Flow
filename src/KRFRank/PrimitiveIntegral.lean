import KRFRank.PrimitiveIdentity
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
import DifferentialGeometry.Analysis.Integration.Measure.OpenPos
import DifferentialGeometry.Analysis.Elliptic.CompactPoisson
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyContinuity

/-! # The integrated Ricci form identity on a compact Kähler surface -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Elliptic

local instance primitiveMeas : MeasurableSpace M := borel M
local instance primitiveBorel : BorelSpace M := ⟨rfl⟩
local notation "μg" => riemannianVolumeMeasure I M
variable [CompactSpace M]


def densityIntegral (g : SmoothRiemannianMetric I M) : ℝ := ∫ x, density g x ∂μg g

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem div_integrable (g : SmoothRiemannianMetric I M) (W : SmoothField I M) :
    Integrable (divergenceG g W) (μg g) := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact (Local.divergence_g_contMDiff g W).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [BoundarylessManifold I M] in
theorem remainder_integral (hk : IsKahler g J) (f : Fn) :
    (∫ x, hessRemainder hk f x ∂μg g) = 0 := by
  let U := tensorFlux g (HessField g f) f
  let W := tensorFlux g (turnField hk (HessField g f)) f
  let L := lapFlux g f
  have hi : Integrable (fun x => divergenceG g U x + divergenceG g W x) (μg g) :=
    (div_integrable g U).add (div_integrable g W)
  change (∫ x, divergenceG g U x + divergenceG g W x - divergenceG g L x ∂μg g) = 0
  rw [integral_sub hi (div_integrable g L),
    integral_add (div_integrable g U) (div_integrable g W)]
  simp only [Global.integral_divergence_eq_zero_of_compact,add_zero,sub_zero]

theorem primitive_integral (hk : IsKahler g J) (f : Fn) (c : ℝ)
    (hd : Module.finrank ℝ E = 4) (hf : ∀ x, ΔG g f x = metricScalarAt g x - c) :
    (∫ x, primitiveEnergy hk f c x ∂μg g) =
      surfaceArea g * c^2 - 2 * densityIntegral g := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hP : Integrable (density g) (μg g) :=
    (density_continuous g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH : Integrable (hessRemainder hk f) (μg g) :=
    (remainder_cont hk f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR := div_integrable g (ricDriftVec g f.contMDiff)
  have hQ := (integrable_const (μ := μg g) (c^2)).sub' (hP.const_mul 2)
  have hT : Integrable (fun x => c^2 - 2 * density g x + 2 * hessRemainder hk f x) (μg g) :=
    hQ.add (hH.const_mul 2)
  have h := funext (fun x => primitive_identity hk f c x hd (hf x))
  rw [h]
  dsimp only
  rw [integral_sub hT (hR.const_mul 8),
    integral_add hQ (hH.const_mul 2),integral_sub (integrable_const _) (hP.const_mul 2)]
  simp only [integral_const_mul,Global.integral_divergence_eq_zero_of_compact,
    remainder_integral hk f,integral_const,smul_eq_mul,mul_zero,sub_zero,add_zero]
  rfl

omit [BoundarylessManifold I M] in
theorem scalar_poisson [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hd : Module.finrank ℝ E = 4) :
    ∃ f : Fn, ∀ x, ΔG g f x = metricScalarAt g x - meanScalarCurvature g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨u,_,hu⟩ := exists_mean_zero_smooth_poisson_scalar_sub_mean g
  refine ⟨⟨fun x => -u x,u.contMDiff.neg⟩,fun x => ?_⟩
  exact (Δ_g_neg g (x := x) u.contMDiff).trans ((congrArg Neg.neg (hu x)).trans (neg_sub _ _))

end AncientKRF.TwoPlanes
end
