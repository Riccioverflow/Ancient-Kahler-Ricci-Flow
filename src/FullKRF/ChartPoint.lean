import FullKRF.JetApprox
import FullKRF.ChartJets
import FullKRF.AssignedScale

/-! # A marked model viewed at any point of the comparison domain -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}

structure ChartPoint (n m : ℕ) (κ ε : ℝ) where
  M : Type u
  [top : TopologicalSpace M]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [smooth : IsManifold (𝓡 n) ∞ M]
  [sep : T2Space M]
  G : SmoothRiemannianMetric (𝓡 n) M
  J : TangentJ (𝓡 n) M
  x : M
  P : MarkedChart G J x m κ ε
  marked : ProductMarking P.D.K m κ P.P
  z : P.D.C.U

attribute [instance] ChartPoint.top ChartPoint.charts ChartPoint.smooth ChartPoint.sep

namespace ChartPoint
variable (p : ChartPoint.{u} n m κ ε)

def model : PointedModel.{u} n m κ where
  X := p.P.D.Y
  H := p.P.D.H
  J := p.P.D.K
  model := p.P.D.model
  p := (p.P.D.C.φ p.z).val

abbrev tangent := p.P.D.T p.z
abbrev base := p.P.D.referenceJet p.z
abbrev jet := p.P.D.modelJet p.z

theorem error (h : Small n m ε) :
    Jet.Approx p.base p.jet ((n:ℝ)*ε) (riemannDiffC 2 ε ε) :=
  ⟨p.P.D.metric_error p.z,p.P.D.complex_error p.z,p.P.D.curvature_error p.z h⟩

variable {e : ℕ → ℝ} (q : ∀ i, ChartPoint.{u} n m κ (e i))
  {l : Filter ℕ}

abbrev alignment := Aligned (fun i => (q i).model) (fun i => (q i).P.P)

theorem related (hs : ∀ i, Small n m (e i)) (he : Tendsto e l (𝓝 0)) :
    Jet.Related (fun i => (q i).base) (fun i => (q i).jet) l := by
  have ht := he.const_mul (n:ℝ)
  rw [mul_zero] at ht
  have hc : Tendsto (fun i => riemannDiffC 2 (e i) (e i)) l (𝓝 0) := by
    have h : Continuous (fun x : ℝ => riemannDiffC 2 x x) := by unfold riemannDiffC; fun_prop
    simpa [Function.comp_def,riemannDiffC] using (h.tendsto (0:ℝ)).comp he
  exact Jet.related ht hc (fun i => (q i).error (hs i))

end ChartPoint
end Overlap

end Paper
end AncientKRF
end
