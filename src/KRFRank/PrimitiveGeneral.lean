import KRFRank.ParallelRepresentative

/-! # The primitive Ricci norm identity in arbitrary dimension -/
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


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
variable [NeZero (Module.finrank ℝ E)]

theorem primitive_square_general (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (hf : ΔG g f x = metricScalarAt g x - c) :
    normSq0S g x 2 (primitiveRic hk f (4*c/(Rk:ℝ)) x) =
      4 * normSq0S g x 2 (metricRicciAt g x) - 4*c^2/(Rk:ℝ) -
      8 * inner0S g x 2 (metricRicciAt g x) (HessField g f x) +
      2 * (inner0S g x 2 (HessField g f x) (HessField g f x) +
      inner0S g x 2 (turnField hk (HessField g f) x) (HessField g f x)) := by
  have ht : metricTracePair0SAt g (turnField hk (HessField g f) x) = ΔG g f x :=
    (metricTracePair0SAt_tensor0SPullbackCLE g g (hk.linearEquiv x)
      (hk.orthogonal x) (HessField g f x)).trans (hess_trace g f x)
  rw [primitiveRic,normSq0S_sub_smul_metricTensor0S,metricTracePair0SAt_sub,
    metricTracePair0SAt_smul,metricTracePair0SAt_add,ht,hess_trace,hf]
  simp only [normSq0S,inner0S_sub_left,inner0S_sub_right,inner0S_add_left,inner0S_add_right,
    inner0S_smul_left,inner0S_smul_right,turn_pair,
    inner0S_symm g x (HessField g f x) (metricRicciAt g x),
    inner0S_symm g x (turnField hk (HessField g f) x) (metricRicciAt g x),
    inner0S_symm g x (HessField g f x) (turnField hk (HessField g f) x),ricci_turn,metricScalarAt]
  have hn : (Rk:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne Rk
  field_simp
  ring

theorem primitive_identity_general (hk : IsKahler g J) (f : Fn) (c : ℝ) (x : M)
    (hf : ΔG g f x = metricScalarAt g x - c) :
    primitiveEnergy hk f (4*c/(Rk:ℝ)) x = 2 * (1 - 2/(Rk:ℝ)) * c^2 - 2 * density g x +
      2 * hessRemainder hk f x - 8 * divergenceG g (ricDriftVec g f.contMDiff) x := by
  rw [primitiveEnergy,primitive_square_general hk f c x hf,hess_energy,ricDriftDiv,density]
  change 4 * normSq0S g x 2 (metricRicciAt g x) - 4*c^2/(Rk:ℝ) -
      8 * inner0S g x 2 (metricRicciAt g x) (HessField g f x) +
      2 * ((ΔG g f x)^2 + hessRemainder hk f x) = 2 * (1 - 2/(Rk:ℝ)) * c^2 -
      2 * ((metricScalarAt g x)^2 - 2 * normSq0S g x 2 (metricRicciAt g x)) +
      2 * hessRemainder hk f x - 8 * (inner0S g x 2 (metricRicciAt g x) (HessField g f x) -
        1/2 * metricScalarAt g x * ΔG g f x)
  rw [hf]
  ring

end AncientKRF.TwoPlanes
end
