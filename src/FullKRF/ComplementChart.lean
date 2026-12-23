import FullKRF.BlockList
import DifferentialGeometry.Topology.Manifold.ULift

/-! # Expressing complementary products in a standard real model -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}


open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
attribute [local instance] uliftChartedSpace isManifold_ulift

universe v
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {I : ModelWithCorners ℝ E E}

structure ComplementChart (I : ModelWithCorners ℝ E E) (Z : Type v)
    [TopologicalSpace Z] [ChartedSpace E Z] where
  l : ℕ
  Y : Type u
  [top : TopologicalSpace Y]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin l)) Y]
  [smooth : IsManifold (𝓡 l) ∞ Y]
  [sep : T2Space Y]
  e : Y ≃ₘ⟮𝓡 l,I⟯ Z

attribute [instance] ComplementChart.top ComplementChart.charts ComplementChart.smooth
  ComplementChart.sep

def ComplementChart.of_self (Z : Type v) [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold I ∞ Z] [T2Space Z] (h : I = 𝓘(ℝ,E)) :
    ComplementChart.{max u v,v} I Z := by
  subst I
  let l := Module.finrank ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin l) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
  let _ := linearRechart (M := Z) L
  let : IsManifold (𝓡 l) ∞ Z := linearRechart_isManifold (M := Z) L ∞
  let Φ : Z ≃ₘ⟮𝓡 l,𝓘(ℝ,E)⟯ Z := (linearRechartDiffeomorph L ∞).symm
  let f : ULift.{u} Z ≃ₘ⟮𝓡 l,𝓡 l⟯ Z := (uliftDiffeomorph (𝓡 l) Z).symm
  exact { l := l, Y := ULift.{u} Z, e := f.trans Φ }

end Paper
end AncientKRF
end
