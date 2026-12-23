import FullKRF.ChartPoint

/-! # Pointwise comparison on the entire intersection of two marked comparison domains -/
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

structure Interior (n m : ℕ) (κ ε : ℝ) extends ChartPoint.{u} n m κ ε where
  y : M
  Q : MarkedChart G J y m κ ε
  right : ProductMarking Q.D.K m κ Q.P
  mem : z.val ∈ Q.D.C.U

namespace Interior
variable (p : Interior.{u} n m κ ε)

abbrev src := p.toChartPoint
def tgt : ChartPoint.{u} n m κ ε where
  M := p.M
  G := p.G
  J := p.J
  x := p.y
  P := p.Q
  marked := p.right
  z := ⟨p.z,p.mem⟩

theorem scale (h : Small n m ε) :
    Jet.Approx p.src.base p.tgt.base (4*(scalarError n*ε)) 0 := by
  refine Jet.Approx.rescale ?_ rfl rfl
  intro v
  have hs := (common_ratio p.P.D.positive p.Q.D.positive
    (show scalarError n * ε ≤ 1/2 by linarith [h.scalar])
    (p.P.D.scale_estimate h.half h.dim p.z)
    (p.Q.D.scale_estimate h.half h.dim ⟨p.z,p.mem⟩)).2
  have he : p.tgt.base.Q v = (metricScalarAt p.G p.y / metricScalarAt p.G p.x) *
      p.src.base.Q v := by
    rw [ChartPoint.base,ChartPoint.base,ModelChart.base_Q,ModelChart.base_Q]
    change metricScalarAt p.G p.y * p.G.inner p.z.val v v = _
    rw [← mul_assoc,div_mul_cancel₀ _ p.P.D.positive.ne']
  rw [he,← sub_one_mul,abs_mul,abs_of_nonneg (show 0 ≤ p.src.base.Q v from p.src.base.nn v)]
  exact mul_le_mul_of_nonneg_right hs (p.src.base.nn v)

variable {e : ℕ → ℝ} {l : Filter ℕ} (q : ∀ i, Interior.{u} n m κ (e i))

theorem related (hs : ∀ i, Small n m (e i)) (he : Tendsto e l (𝓝 0)) :
    Jet.Related (fun i => (q i).src.jet) (fun i => (q i).tgt.jet) l := by
  have ht := (he.const_mul (scalarError n)).const_mul 4
  rw [mul_zero,mul_zero] at ht
  exact (ChartPoint.related (fun i => (q i).src) hs he).symm.trans
    ((Jet.related ht tendsto_const_nhds (fun i => (q i).scale (hs i))).trans
      (ChartPoint.related (fun i => (q i).tgt) hs he))

end Interior
end Overlap

end Paper
end AncientKRF
end
