import KRFRank.HessianFlux

/-! # The Hermitian Hessian energy and the divergence remainder -/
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


def lapFlux (g : SmoothRiemannianMetric I M) (f : Fn) : SmoothField I M :=
  ⟨fun x => (ΔG g f x) • gradG g f x,
    (Local.divergence_g_contMDiff g (gradG g f)).smul_section (gradG g f).contMDiff⟩

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem lapFlux_div (g : SmoothRiemannianMetric I M) (f : Fn) (x : M) :
    divergenceG g (lapFlux g f) x = (ΔG g f x)^2 +
      mvfderiv (I := I) (ΔG g f) x (gradientFun g f x) := by
  have hl : ContMDiff I 𝓘(ℝ,ℝ) ∞ (ΔG g f) := Local.divergence_g_contMDiff g (gradG g f)
  rw [← divergence_levi_eq]
  change divergence (leviCivitaConnection g) ((ΔG g f) • (fun y => gradG g f y)) x = _
  rw [divergence_smul _ inferInstance (hl.contMDiffAt.mdifferentiableAt (by simp))
    ((gradG g f).contMDiff.contMDiffAt.mdifferentiableAt (by simp)),
    show divergence (leviCivitaConnection g) (fun y => gradG g f y) x = ΔG g f x from
      divergence_levi_eq g (gradG g f) x,sq]
  rfl

def hessRemainder (hk : IsKahler g J) (f : Fn) (x : M) : ℝ :=
    divergenceG g (tensorFlux g (HessField g f) f) x +
    divergenceG g (tensorFlux g (turnField hk (HessField g f)) f) x -
    divergenceG g (lapFlux g f) x

theorem hess_energy (hk : IsKahler g J) (f : Fn) (x : M) :
    inner0S g x 2 (HessField g f x) (HessField g f x) +
      inner0S g x 2 (turnField hk (HessField g f) x) (HessField g f x) =
    (ΔG g f x)^2 + hessRemainder hk f x := by
  rw [hessRemainder,hessFlux_div,turnFlux_div,lapFlux_div]
  ring

end AncientKRF.TwoPlanes
end
