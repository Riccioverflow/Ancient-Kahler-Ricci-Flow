import KRFFactor.Balls

/-! # Passing noncollapse to positive-dimensional factors under a scalar comparison -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF.Factor
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {l m : ℕ} {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
  {κ δ : ℝ}

open DifferentialGeometry.Geometry.Comparison.BonnetMyers
variable [SigmaCompactSpace N] [SigmaCompactSpace X]

private theorem expand_volume {r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hr : 0 < r)
    (p : N) (hκ : 0 < κ)
    (hv : ENNReal.ofReal (κ / unitVol m) * ENNReal.ofReal (δ*r)^l ≤ vol g p (δ*r)) :
    ENNReal.ofReal (κ / unitVol m * δ^l) * ENNReal.ofReal r^Module.finrank ℝ (EuclideanSpace ℝ (Fin l)) ≤
      vol g p r := by
  have hk := unitVol_pos m
  rw [finrank_euclideanSpace_fin,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hδ.le,
    mul_assoc,← mul_pow,← ENNReal.ofReal_mul hδ.le]
  exact hv.trans (MeasureTheory.measure_mono
    (riemannianBallOf_mono g p (mul_le_of_le_one_left hr.le hδ')))

private theorem rescale_factor {r a : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (ha : δ^2*a ≤ 1/r^2) : a ≤ 1/(δ*r)^2 := by
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at ha
  rw [mul_pow,← mul_assoc,mul_comm a]
  exact ha

theorem factor_nc [NeZero l] [NeZero m] [ConnectedSpace N] [ConnectedSpace X]
    [T2Space (TangentBundle (𝓡 l) N)] [T2Space (TangentBundle (𝓡 m) X)]
    (hg : RiemannianMetricComplete g) (hk : RiemannianMetricComplete k)
    (hg' : RicciBoundedBelow g 0) (hk' : RicciBoundedBelow k 0)
    (nc : SliceNoncollapsed (g.prod k) κ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : ∀ x y, δ^2 * (metricScalarAt g x + metricScalarAt k y) ≤
      min (metricScalarAt g x) (metricScalarAt k y)) :
    SliceNoncollapsed g (κ / unitVol m * δ^l) ∧
      SliceNoncollapsed k (κ / unitVol l * δ^m) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin l))) := ⟨by simpa using NeZero.ne l⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := ⟨by simpa using NeZero.ne m⟩
  have hc (a b : ℕ) := mul_pos (div_pos nc.1 (unitVol_pos a)) (pow_pos hd b)
  refine ⟨⟨hc m l,?_⟩,⟨hc l m,?_⟩⟩
  · intro p r hr hR
    let q := Classical.arbitrary X
    have hh := factor_bounds g k hg hk hg' hk' nc p q (mul_pos hd hr)
      (fun x hx y _ => rescale_factor hd hr (((hs x y).trans (min_le_left _ _)).trans
        (hR x (riemannianBallOf_mono g p (mul_le_of_le_one_left hr.le hd') hx))))
    simp only [finrank_euclideanSpace_fin] at hh
    exact expand_volume hd hd' hr p nc.1 hh.1
  intro q r hr hR
  let p := Classical.arbitrary N
  have hh := factor_bounds g k hg hk hg' hk' nc p q (mul_pos hd hr)
    (fun x _ y hy => rescale_factor hd hr (((hs x y).trans (min_le_right _ _)).trans
      (hR y (riemannianBallOf_mono k q (mul_le_of_le_one_left hr.le hd') hy))))
  simp only [finrank_euclideanSpace_fin] at hh
  exact expand_volume hd hd' hr q nc.1 hh.2

end AncientKRF.Factor
end
