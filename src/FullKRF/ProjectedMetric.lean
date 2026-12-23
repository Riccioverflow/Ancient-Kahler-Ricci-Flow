import FullKRF.AlignedDirections

/-! # Pointwise estimates for an actual projected differential in the marked product charts -/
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

namespace ChartPoint
variable (p : ChartPoint.{u} n m κ ε) (j : Fin p.P.P.count)

def metric (v w : Space (p.P.P.B j).d) : ℝ :=
  (p.P.P.B j).g.inner (p.P.P.proj j p.model.p) v w

def omega (v w : Space (p.P.P.B j).d) : ℝ :=
  p.metric j (p.P.P.K j (p.P.P.proj j p.model.p) v) w

theorem omega_frame {d : ℕ} {b : ℝ} {A : PointedFactor.{u} d b}
    (U : LeafFrame A p.P.P p.model.p j) (v w : Space d) :
    p.omega j (U.L v) (U.L w) = A.unitForm (A.complex v) w := by
  rw [omega,← U.complex]
  exact U.metric _ _

end ChartPoint

namespace Interior
variable (p : Interior.{u} n m κ ε) (i : Fin p.P.P.count) (j : Fin p.Q.P.count)

def along : Space (p.P.P.B i).d →ₗ[ℝ] Space n :=
  (p.src.tangent.symm.trans p.tgt.tangent).toLinearMap.comp ((p.P.P.B i).inc p.src.model.p)

def projected : Space (p.P.P.B i).d →ₗ[ℝ] Space (p.Q.P.B j).d :=
  ((p.Q.P.B j).pr p.tgt.model.p).comp (p.along i)

def total (v : Space (p.P.P.B i).d) :=
  p.Q.D.H.inner p.tgt.model.p (p.along i v) (p.along i v)

def part (v : Space (p.P.P.B i).d) :=
  p.tgt.metric j (p.projected i j v) (p.projected i j v)

structure Strong (δ : ℝ) : Prop where
  upper : ∀ v, p.total i v ≤ (1+δ) * p.src.metric i v v
  lower : ∀ v, (1-δ) * p.src.metric i v v ≤ p.part i j v
  form : ∀ v, p.src.metric i v v ≤ 1 → ∀ w, p.src.metric i w w ≤ 1 →
    |p.tgt.omega j (p.projected i j v) (p.projected i j w) - p.src.omega i v w| ≤ δ

variable {d k : ℕ} {b c : ℝ} {A : PointedFactor.{u} d b} {C : PointedFactor.{u} k c}
    (U : LeafFrame A p.P.P p.src.model.p i) (W : LeafFrame C p.Q.P p.tgt.model.p j)

theorem project_frame (v : Space d) :
    p.projected i j (U.L v) =
      W.L ((p.src.direction U).component (p.tgt.direction W) v) :=
  (W.eval (p.along i (U.L v))).symm

theorem total_frame (v : Space d) :
    p.total i (U.L v) = p.tgt.jet.Q ((p.src.direction U).L v) :=
  (p.Q.D.model_B p.tgt.z ((p.src.direction U).L v) ((p.src.direction U).L v)).symm

end Interior
end Overlap

end Paper
end AncientKRF
end
