import KRFRadius.Volume
import KRFRadius.Gronwall
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Radius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ D s K : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
local instance measurableE : MeasurableSpace E := borel E
local instance borelE : BorelSpace E := ⟨rfl⟩
local notation "N" => Module.finrank ℝ E
def Ratio (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] (D κ s : ℝ) : Prop :=
  ENNReal.ofReal D <
    ENNReal.ofReal (s/2) * (ENNReal.ofReal κ * ENNReal.ofReal s ^ (Module.finrank ℝ E)) /
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
        ENNReal.ofReal (hyperbolicRadialVolume 0 ((Module.finrank ℝ E)-1) s) +
       (volume : Measure E).toSphere univ *
        ENNReal.ofReal (hyperbolicRadialVolume 0 ((Module.finrank ℝ E)-1) (s+s)))

theorem scale (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] (hd : 0 < D) (hk : 0 < κ) :
    ∃ s : ℝ, D < s ∧ Ratio E D κ s :=
  volume_scale _ _ (measure_ne_top _ _) (measure_ne_top _ _) (Module.finrank ℝ E) (NeZero.pos _) hd hk

def Small (n : ℕ) (s K : ℝ) : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 8*s →
    gronwallBound 0 (max (Real.sqrt n * K * a^2) 1)
      (Real.sqrt n * K * a^2) 1 ≤ 1/4


end Radius
end AncientKRF
