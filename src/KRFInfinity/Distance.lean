import KRFRadius.End
import DifferentialGeometry.Geometry.Metric.Family.Comparison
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


namespace Infinity
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter Harnack Harnack.Height
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
  {p : M} [SigmaCompactSpace M] [ConnectedSpace M]
  {h : EternalKappaSolution S J κ}
omit [BoundarylessManifold I M] in
theorem radius_compare (h : EternalKappaSolution S J κ) (peak : ScalarPeak S p)
    (x y : M) (s t : ℝ) :
    radius S x s y ≤ Real.exp |s - t| * radius S x t y := by
  have d := riemannianEDistOf_le_exp_mul_of_abs_deriv_le S.metric
    (a := min s t) (b := max s t) (K := 2) (s := s) (t := t)
    (fun u _ z v => ⟨_,(h.equation u z v v).hasDerivWithinAt,by
      have hn := ricci_nonneg (h.kahler u) z (h.bk u z) v
      have hr := Radial.ricci_diag (h.kahler u) z (h.bk u z) v
      have sc : S.scalar u z = metricScalarAt (S.metric u) z := by
        simp [metricScalarAt,SolutionFamily.scalar_apply,SolutionFamily.ricciAt]
      rw [← sc] at hr
      rw [abs_of_nonpos (by nlinarith : -2 * metricRicciAt (S.metric u) z (vec2 v v) ≤ 0),
        metricRicciAt_apply_eq_ricciTensor]
      have nn : 0 ≤ (S.metric u).inner z v v := (euclidean (h.kahler u) z).nonneg v
      linarith [mul_le_mul_of_nonneg_right (peak.bounds u z).2 nn]⟩)
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ x y
  norm_num at d
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (riemannianEDistOf_ne_top _ _ _)) d
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at e

end Infinity
end AncientKRF
