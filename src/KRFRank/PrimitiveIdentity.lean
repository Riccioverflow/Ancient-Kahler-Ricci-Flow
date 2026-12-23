import KRFRank.LaplacianFlux
import KRFRank.HessianSquare
import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection

/-! # A local identity for the trace-free part of the Ricci form modulo complex Hessians -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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


def primitiveEnergy (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M) : ℝ :=
  normSq0S g x 2 (primitiveRic hk f c x)

theorem primitive_identity (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (hd : Module.finrank ℝ E = 4) (hf : ΔG g f x = metricScalarAt g x - c) :
    primitiveEnergy hk f c x = c^2 - 2 * density g x +
      2 * hessRemainder hk f x - 8 * divergenceG g (ricDriftVec g f.contMDiff) x := by
  rw [primitiveEnergy,primitiveRic_square hk f c x hd hf,hess_energy,ricDriftDiv,density]
  change 4 * normSq0S g x 2 (metricRicciAt g x) - c ^ 2 -
      8 * inner0S g x 2 (metricRicciAt g x) (HessField g f x) +
      2 * ((ΔG g f x)^2 + hessRemainder hk f x) = c^2 -
      2 * ((metricScalarAt g x)^2 - 2 * normSq0S g x 2 (metricRicciAt g x)) +
      2 * hessRemainder hk f x - 8 * (inner0S g x 2 (metricRicciAt g x) (HessField g f x) -
        1/2 * metricScalarAt g x * ΔG g f x)
  rw [hf]
  ring

omit [BoundarylessManifold I M] in
theorem remainder_cont (hk : IsKahler g J) (f : Fn) :
    Continuous (hessRemainder hk f) := by
  exact ((Local.divergence_g_contMDiff g (tensorFlux g (HessField g f) f)).continuous.add
    (Local.divergence_g_contMDiff g (tensorFlux g (turnField hk (HessField g f)) f)).continuous).sub
      (Local.divergence_g_contMDiff g (lapFlux g f)).continuous

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem density_continuous (g : SmoothRiemannianMetric I M) : Continuous (density g) := by
  have hr := (metricScalar_smooth g).continuous
  have hn := (normSq0S_smooth g (metricRicci g)).continuous
  exact (hr.pow 2).sub ((continuous_const (y := (2:ℝ))).mul hn)

theorem primitive_continuous (hk : IsKahler g J) (f : Fn) (c : ℝ)
    (hd : Module.finrank ℝ E = 4) (hf : ∀ x, ΔG g f x = metricScalarAt g x - c) :
    Continuous (primitiveEnergy hk f c) := by
  have h := funext (fun x => primitive_identity hk f c x hd (hf x))
  rw [h]
  exact ((continuous_const.sub ((continuous_const (y := (2:ℝ))).mul (density_continuous g))).add
    ((continuous_const (y := (2:ℝ))).mul (remainder_cont hk f))).sub
    ((continuous_const (y := (8:ℝ))).mul
      (Local.divergence_g_contMDiff g (ricDriftVec g f.contMDiff)).continuous)

end AncientKRF.TwoPlanes
end
