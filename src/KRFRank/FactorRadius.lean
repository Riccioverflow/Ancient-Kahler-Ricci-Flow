import KRFFactor.Balls

/-! # Passing noncollapse to both surfaces under a scalar comparison -/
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

variable {N X : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 2) N} {k : SmoothRiemannianMetric (𝓡 2) X}
  {κ δ : ℝ}

open DifferentialGeometry.Geometry.Comparison.BonnetMyers
variable [SigmaCompactSpace N] [SigmaCompactSpace X]

private theorem enlarge {r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hr : 0 < r)
    (p : N) (hκ : 0 < κ)
    (hv : ENNReal.ofReal (κ / unitVol 2) * ENNReal.ofReal (δ*r)^2 ≤ vol g p (δ*r)) :
    ENNReal.ofReal (κ / unitVol 2 * δ^2) * ENNReal.ofReal r^Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ≤
      vol g p r := by
  have hk := unitVol_pos 2
  rw [finrank_euclideanSpace_fin,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hδ.le,
    mul_assoc,← mul_pow,← ENNReal.ofReal_mul hδ.le]
  exact hv.trans (MeasureTheory.measure_mono
    (riemannianBallOf_mono g p (mul_le_of_le_one_left hr.le hδ')))

private theorem rescale {r a : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (ha : δ^2*a ≤ 1/r^2) : a ≤ 1/(δ*r)^2 := by
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at ha
  rw [mul_pow,← mul_assoc,mul_comm a]
  exact ha

theorem surface_nc [ConnectedSpace N] [ConnectedSpace X]
    [T2Space (TangentBundle (𝓡 2) N)] [T2Space (TangentBundle (𝓡 2) X)]
    (hg : RiemannianMetricComplete g) (hk : RiemannianMetricComplete k)
    (hg' : RicciBoundedBelow g 0) (hk' : RicciBoundedBelow k 0)
    (nc : SliceNoncollapsed (g.prod k) κ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hs : ∀ x y, δ^2 * (metricScalarAt g x + metricScalarAt k y) ≤
      min (metricScalarAt g x) (metricScalarAt k y)) :
    SliceNoncollapsed g (κ / unitVol 2 * δ^2) ∧
      SliceNoncollapsed k (κ / unitVol 2 * δ^2) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) := ⟨by simp⟩
  have hc := mul_pos (div_pos nc.1 (unitVol_pos 2)) (pow_pos hd 2)
  refine ⟨⟨hc,?_⟩,⟨hc,?_⟩⟩
  · intro p r hr hR
    let q := Classical.arbitrary X
    have hh := factor_bounds g k hg hk hg' hk' nc p q (mul_pos hd hr)
      (fun x hx y _ => rescale hd hr (((hs x y).trans (min_le_left _ _)).trans
        (hR x (riemannianBallOf_mono g p (mul_le_of_le_one_left hr.le hd') hx))))
    rw [finrank_euclideanSpace_fin] at hh
    exact enlarge hd hd' hr p nc.1 hh.1
  intro q r hr hR
  let p := Classical.arbitrary N
  have hh := factor_bounds g k hg hk hg' hk' nc p q (mul_pos hd hr)
    (fun x _ y hy => rescale hd hr (((hs x y).trans (min_le_right _ _)).trans
      (hR y (riemannianBallOf_mono k q (mul_le_of_le_one_left hr.le hd') hy))))
  rw [finrank_euclideanSpace_fin] at hh
  exact enlarge hd hd' hr q nc.1 hh.2

end AncientKRF.Factor
end
