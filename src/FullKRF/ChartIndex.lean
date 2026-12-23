import FullKRF.NormalizedChart
import FullKRF.WindowComparison

/-! # A uniform terminal model scale for controlled noncompact rescalings -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}


namespace FiniteKahler

theorem chart_index {m : ℕ} [NeZero n] (hd : n = 2*m) (κ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ i, ∀ P : FiniteSample.{u} n κ 4 i, NoncompactSpace P.X →
      P.rescaled.scalar 0 P.p = 1 → NearModel (P.rescaled.metric 0) P.J P.p m κ ε := by
  by_contra! h
  choose D hx hv hbad using h
  let B := FiniteSample.sequence D (by norm_num)
  obtain ⟨c⟩ := B.extract
  have hn : B.Noncollapsing := FiniteSample.noncollapsed D _
  have hm := c.model hn hx hd hv
  obtain ⟨σ,hσ,hJ⟩ := c.structures
  let η := min ε (1/2:ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨j,hj⟩ := (c.comparison hσ hJ hη hη').exists
  let P : PointedModel.{u} n m κ :=
    { X := c.P.M, H := c.S.metric 0, J := c.complex, model := hm, p := c.P.basepoint }
  exact hbad (c.index (σ j)) ⟨P,η,min_le_left _ _,hj⟩

end FiniteKahler
end Paper
end AncientKRF
end
