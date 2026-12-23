import KRFRank.PrimitiveIntegral
import KRFRank.RicciPotential
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyContinuity
import DifferentialGeometry.Analysis.Integration.Measure.OpenPos

/-! # Hodge index inequality for the Ricci form on a compact Kähler surface -/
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

attribute [local instance] primitiveMeas primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
variable [CompactSpace M]


/-- Total scalar curvature squared minus twice volume times the Ricci density integral. -/
def ricciDiscriminant (g : SmoothRiemannianMetric I M) : ℝ :=
  (totalScalarCurvature g)^2 - 2 * surfaceArea g * densityIntegral g

theorem discriminant_identity [Nonempty M] (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) (f : Fn)
    (hf : ∀ x, ΔG g f x = metricScalarAt g x - meanScalarCurvature g) :
    ricciDiscriminant g = surfaceArea g *
      ∫ x, primitiveEnergy hk f (meanScalarCurvature g) x ∂μg g := by
  rw [primitive_integral hk f _ hd hf,ricciDiscriminant,meanScalarCurvature]
  have hp := surfaceArea_pos g
  field_simp

theorem hodge_index [ConnectedSpace M] (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) :
    0 ≤ ricciDiscriminant g := by
  obtain ⟨f,hf⟩ := scalar_poisson g hd
  rw [discriminant_identity hk hd f hf]
  exact mul_nonneg (surfaceArea_pos g).le (integral_nonneg fun x => normSq0S_nonneg g x 2 _)

theorem discriminant_zero_iff [ConnectedSpace M] (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) :
    ricciDiscriminant g = 0 ↔ ∃ f : Fn, RicciPotential g J f (meanScalarCurvature g) := by
  constructor
  · intro hc
    obtain ⟨f,hf⟩ := scalar_poisson g hd
    rw [discriminant_identity hk hd f hf] at hc
    have hz := (mul_eq_zero.mp hc).resolve_left (surfaceArea_pos g).ne'
    let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    have he := primitive_continuous hk f _ hd hf
    have hz' := DifferentialGeometry.Analysis.eq_zero_of_integral_eq_zero_of_continuous_nonneg
      (μg g) he (fun x => normSq0S_nonneg g x 2 _)
      (he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hz
    exact ⟨f,(primitive_zero_iff hk f _).mp fun x =>
      (normSq0S_eq_zero_iff g x 2 _).mp (congrFun hz' x)⟩
  rintro ⟨f,hf⟩
  rw [discriminant_identity hk hd f (RicciPotential.trace hk hd hf)]
  have hz := (primitive_zero_iff hk f _).mpr hf
  have he (x : M) : primitiveEnergy hk f (meanScalarCurvature g) x = 0 :=
    (normSq0S_eq_zero_iff g x 2 _).mpr (hz x)
  simp only [he, integral_zero, mul_zero]

theorem RicciPotential.total (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    {f : Fn} {c : ℝ} (he : RicciPotential g J f c) :
    totalScalarCurvature g = surfaceArea g * c := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hi : Integrable (metricScalarAt g) (μg g) :=
    (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz : (∫ x, ΔG g f x ∂μg g) = 0 :=
    Global.integral_divergence_eq_zero_of_compact g (gradG g f)
  rw [show ΔG g f = (fun x => metricScalarAt g x - c) from funext (he.trace hk hd),
    integral_sub hi (integrable_const _),integral_const,smul_eq_mul] at hz
  exact sub_eq_zero.mp hz

theorem RicciPotential.mean [Nonempty M] (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4)
    {f : Fn} {c : ℝ} (he : RicciPotential g J f c) : meanScalarCurvature g = c := by
  rw [meanScalarCurvature,he.total hk hd]
  have hp := surfaceArea_pos g
  field_simp

theorem RicciPotential.discriminant [ConnectedSpace M] (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) {f : Fn} {c : ℝ} (he : RicciPotential g J f c) :
    ricciDiscriminant g = 0 := by
  rw [discriminant_zero_iff hk hd,he.mean hk hd]
  exact ⟨f,he⟩

end AncientKRF.TwoPlanes
end
