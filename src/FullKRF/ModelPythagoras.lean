import FullKRF.ModelEnergy
import FullKRF.ModelActions

/-! # Pythagoras for the covering metric, including zero-dimensional factors -/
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

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

open Conjugacy


open DifferentialGeometry.Geometry.Metric.Comparison

theorem D_sq_eq (x y : A.total m) :
    A.D x y ^ 2 = A.d x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2 := by
  apply le_antisymm (A.D_sq x y)
  by_cases hk : k = 0
  · let : Subsingleton A.X := singleton_of_dim_zero hk
    rw [Subsingleton.elim x.1 y.1,d,riemannianEDistOf_self,ENNReal.toReal_zero,zero_pow
      (by decide : 2 ≠ 0),zero_add]
    exact pow_le_pow_left₀ dist_nonneg (A.snd_le x y) _
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [Module.finrank_prod,finrank_euclideanSpace_fin]; omega⟩
  let := inducedMetricSpace (A.bar m)
  have hK : IsCompact (Metric.closedBall x (dist x y + 1)) := by
    refine (isCompact_univ (X := A.X) |>.prod
      (isCompact_closedBall x.2 (dist x y + 1))).of_isClosed_subset Metric.isClosed_closedBall ?_
    intro z hz
    exact ⟨mem_univ _,Metric.mem_closedBall.mpr
      ((A.snd_le z x).trans (Metric.mem_closedBall.mp hz))⟩
  obtain ⟨γ,hx,hy,hg,_,_,_,_,hs⟩ :=
    exists_smooth_geodesic_minimizer_of_isCompact_closedBall (A.bar m)
      (fun _ _ => rfl) hK (by linarith : dist x y < _)
  have he := A.product_energy hg
  rw [hx,hy] at he
  apply he.trans_eq
  unfold curveEnergy
  calc
    _ = ∫ _t in (0:ℝ)..1, (A.D x y)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      exact hs
    _ = _ := by simp

theorem bar_distance {T : A.total m → B.total m}
    (h : ∀ x y, riemannianEDistOf B.g (T x).1 (T y).1 = riemannianEDistOf A.g x.1 y.1)
    (h' : ∀ x y, dist (T x).2 (T y).2 = dist x.2 y.2) (x y : A.total m) :
    riemannianEDistOf (B.bar m) (T x) (T y) = riemannianEDistOf (A.bar m) x y := by
  have hsq : B.D (T x) (T y) ^ 2 = A.D x y ^ 2 := by
    rw [B.D_sq_eq,A.D_sq_eq,d,d,h,h']
  have he : B.D (T x) (T y) = A.D x y := by
    nlinarith [B.D_nonneg (T x) (T y),A.D_nonneg x y]
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (B.bar m) _ _),
    ← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (A.bar m) _ _)]
  exact congrArg ENNReal.ofReal he

theorem rotate_distance (a : A.rotations m) (x y : A.total m) :
    riemannianEDistOf (A.bar m) (A.rotate a x) (A.rotate a y) =
      riemannianEDistOf (A.bar m) x y := by
  let := inducedMetricSpace A.g
  apply A.bar_distance A (T := A.rotate a)
  · exact fun z w => a.1.isometry z.1 w.1
  · exact fun z w => a.2.isometry.dist_eq z.2 w.2

end RealFactor

end Paper
end AncientKRF
end
