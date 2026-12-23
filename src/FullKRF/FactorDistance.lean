import FullKRF.RealFactorDiameter
import DifferentialGeometry.Geometry.Metric.Distance.EuclideanBall
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

/-! # Real distances on a model and its compact and Euclidean factors -/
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
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

def d (x y : A.X) : ℝ := (riemannianEDistOf A.g x y).toReal
def D (x y : A.total m) : ℝ := (riemannianEDistOf (A.bar m) x y).toReal

theorem d_nonneg (x y : A.X) : 0 ≤ A.d x y := ENNReal.toReal_nonneg
theorem D_nonneg (x y : A.total m) : 0 ≤ A.D x y := ENNReal.toReal_nonneg

theorem d_bounded (x y : A.X) : A.d x y ≤ Real.sqrt (2*((k:ℝ)-1)) * Real.pi := by
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top (A.diameter x y)).trans
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem D_comm (x y : A.total m) : A.D x y = A.D y x := by
  unfold D
  rw [riemannianEDistOf_comm]

theorem D_triangle (x y z : A.total m) : A.D x z ≤ A.D x y + A.D y z := by
  have h := riemannianEDistOf_triangle (A.bar m) x y z
  unfold D
  rw [← ENNReal.toReal_add (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨riemannianEDistOf_ne_top _ _ _,riemannianEDistOf_ne_top _ _ _⟩) h

theorem fst_le (x y : A.total m) : A.d x.1 y.1 ≤ A.D x y :=
  ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _)
    (riemannianEDistOf_fst_le_prod A.g euclideanMetric x y)

theorem snd_le (x y : A.total m) : dist x.2 y.2 ≤ A.D x y := by
  have h := riemannianEDistOf_snd_le_prod A.g euclideanMetric x y
  rw [riemannianEDistOf_euclideanMetric,edist_dist] at h
  simpa only [D,bar,ENNReal.toReal_ofReal dist_nonneg] using
    ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) h

theorem D_left (x y : A.X) (p : EuclideanSpace ℝ (Fin m)) :
    A.D (x,p) (y,p) = A.d x y := by
  rw [D,bar,riemannianEDistOf_prod_left,d]

theorem D_right (x : A.X) (p q : EuclideanSpace ℝ (Fin m)) :
    A.D (x,p) (x,q) = dist p q := by
  rw [D,bar,riemannianEDistOf_prod_right,riemannianEDistOf_euclideanMetric,
    edist_dist,ENNReal.toReal_ofReal dist_nonneg]

theorem D_le_add (x y : A.total m) : A.D x y ≤ A.d x.1 y.1 + dist x.2 y.2 := by
  obtain ⟨a,p⟩ := x
  obtain ⟨b,q⟩ := y
  simpa only [A.D_left,A.D_right] using A.D_triangle (a,p) (b,p) (b,q)

end RealFactor

end Paper
end AncientKRF
end
