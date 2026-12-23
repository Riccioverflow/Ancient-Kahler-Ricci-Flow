import KRFLocal.Frame
import KRFLocal.Test

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Local
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}

local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]

theorem unit_slot (h : EternalKappaSolution S J κ) (hτ : Continuous τ) (hb : Continuous b)
    (V : Idx → VF I M) {u : P → E} (hu : ContinuousAt u z)
    (hinj : Function.Injective (basisMap V (b z))) (hne : u z ∈ Metric.sphere (0:E) 1)
    (a : ℝ) :
    Slot I z b (fun q => direction ((system h a).g (τ q) (b q)) (basisMap V (b q)) (u q)) := by
  have hn : u z ≠ 0 := by
    intro hh
    simp [hh] at hne
  have hd := basis_slot V b hu
  have hc := metric h hτ hb hd hd
  have hp := (system h a).positive (τ z) (b z) (basisMap V (b z) (u z))
    (fun hh => hn (hinj (hh.trans (map_zero _).symm)))
  exact hd.smul (hc.sqrt.inv₀ (Real.sqrt_pos.mpr hp).ne')

variable {a b' K : ℝ} {ρ : ℝ → M → ℝ}

theorem past (h : EternalKappaSolution S J κ) (r : Exhaustion S ρ K a b')
    (ε L t : ℝ) (ht : t ∈ Ioc a b') (x : M) (w v : TangentSpace I x) :
    ContinuousWithinAt (fun s => (system h a).test ρ ε L a s x w v) (Iio t) t := by
  exact (perturbed_at h continuous_id continuous_const ht.1 (slot_const t x w)
    (slot_const t x v) (r.cont (t,x) ht) ε L).continuousWithinAt

end Harnack.Local
end AncientKRF
