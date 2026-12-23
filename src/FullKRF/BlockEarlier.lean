import FullKRF.CompactBlock

/-! # A dimensional scalar bound on every earlier slice of every compact block -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace CompactBlock
open Symmetry TwoPlanes
variable (A : CompactBlock.{u})

theorem affine : AffineEvolution A.F := by
  intro t ht x v w
  exact (affine_metric_of_scalar A.sol.kahler A.sol.bk
    (fun _ h => (symmetry_of_hermitian A.symmetric h.le).scalar) ht x v w).2

theorem past (ht : t < 0) (x : A.X) :
    2*(-t) * A.F.S.scalar t x ≤ (A.d:ℝ) := by
  obtain ⟨e,c,he,hc,_,hs⟩ := (A.affine.nonneg t ht.le x).eigenframe
  change 2*(-t) * metricScalarAt (A.F.S.metric t) x ≤ _
  rw [← hs,Finset.mul_sum]
  have hu (i) : 2*(-t)*c i ≤ 1 := by
    have hd := A.affine.pointwise ht x (e i)
    rw [← inner_ricEndoRaisedFib,hc,map_smul,smul_apply,smul_eq_mul,he,ite_eq_left rfl,
      mul_one] at hd
    exact hd
  exact (Finset.sum_le_sum (fun i _ => hu i)).trans_eq (by simp)

theorem earlier (ht : t ≤ 0) {r : ℝ} (hr : 0 < r) (x : A.X) :
    metricScalarAt (A.F.S.metric (t-r^2)) x ≤ A.d / r^2 := by
  have h : t-r^2 < 0 := sub_neg.mpr (ht.trans_lt (sq_pos_of_pos hr))
  have hs := A.past h x
  have hn := (A.sol.curvature h.le x).1
  change A.F.S.scalar (t-r^2) x ≤ _
  rw [le_div_iff₀ (sq_pos_of_pos hr),mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg r] : r^2 ≤ 2 * -(t-r^2)) hn).trans hs

end CompactBlock

end Paper
end AncientKRF
end
