import KRFRank.PrimitiveGeneral

/-! # The integrated Ricci inequality and equality in the presence of a potential -/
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


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {ρ : Fin (Module.finrank ℝ E) → ℝ}

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open EntropyRigidity
attribute [local instance] primitiveMeas primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
variable [CompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem primitive_integral_general (hk : IsKahler g J) (f : Fn) (c : ℝ)
    (hf : ∀ x, ΔG g f x = metricScalarAt g x - c) :
    (∫ x, primitiveEnergy hk f (4*c/(Rk:ℝ)) x ∂μg g) =
      surfaceArea g * (2 * (1 - 2/(Rk:ℝ)) * c^2) - 2 * densityIntegral g := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hP : Integrable (density g) (μg g) :=
    (density_continuous g).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH : Integrable (hessRemainder hk f) (μg g) :=
    (remainder_cont hk f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR := div_integrable g (ricDriftVec g f.contMDiff)
  have hQ := (integrable_const (μ := μg g) (2 * (1 - 2/(Rk:ℝ)) * c^2)).sub' (hP.const_mul 2)
  have hT : Integrable (fun x => 2 * (1 - 2/(Rk:ℝ)) * c^2 - 2 * density g x + 2 * hessRemainder hk f x) (μg g) :=
    hQ.add (hH.const_mul 2)
  have h := funext (fun x => primitive_identity_general hk f c x (hf x))
  rw [h]
  dsimp only
  rw [integral_sub hT (hR.const_mul 8),
    integral_add hQ (hH.const_mul 2),integral_sub (integrable_const _) (hP.const_mul 2)]
  simp only [integral_const_mul,Global.integral_divergence_eq_zero_of_compact,
    remainder_integral hk f,integral_const,smul_eq_mul,mul_zero,sub_zero,add_zero]
  rw [mul_left_comm (2 * (1 - 2/(Rk:ℝ)))]
  rfl


theorem density_estimate_general (hk : IsKahler g J) (f : Fn)
    (hf : ∀ x, ΔG g f x = metricScalarAt g x - c) :
    densityIntegral g ≤ surfaceArea g * (1 - 2/(Rk:ℝ)) * c^2 := by
  have hp : 0 ≤ ∫ x, primitiveEnergy hk f (4*c/(Rk:ℝ)) x ∂μg g :=
    integral_nonneg fun x => normSq0S_nonneg g x 2 _
  rw [primitive_integral_general hk f c hf] at hp
  linarith only [hp]

theorem RicciPotential.density_eq (hk : IsKahler g J) {f : Fn}
    (hf : ∀ x, ΔG g f x = metricScalarAt g x - c)
    (he : RicciPotential g J f (4*c/(Rk:ℝ))) :
    densityIntegral g = surfaceArea g * (1 - 2/(Rk:ℝ)) * c^2 := by
  have hz := (primitive_zero_iff hk f _).mpr he
  have he' (x : M) : primitiveEnergy hk f (4*c/(Rk:ℝ)) x = 0 :=
    (normSq0S_eq_zero_iff g x 2 _).mpr (hz x)
  have hp := primitive_integral_general hk f c hf
  simp only [he',integral_zero] at hp
  linarith only [hp]

end AncientKRF.TwoPlanes
end
