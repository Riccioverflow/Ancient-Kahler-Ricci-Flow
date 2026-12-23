import KRFFactor.Transport

/-! # Restrict the soliton equation to the first factor of a product -/

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Factor
set_option maxHeartbeats 1600000

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X]

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

variable {D A P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace A] {L : ModelWithCorners ℝ D A} [L.Boundaryless]
  [TopologicalSpace P] [ChartedSpace A P] [IsManifold L ∞ P] [T2Space P]


open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

omit [I.Boundaryless] [J.Boundaryless] in
theorem swap_isometry (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J X) :
    pullbackMetricCross (g.prod h) (Diffeomorph.prodComm J I X M ∞) = h.prod g := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  have hd : mfderiv (J.prod I) (I.prod J) (Prod.swap : X × M → M × X) p =
        (ContinuousLinearMap.snd ℝ F E).prod (ContinuousLinearMap.fst ℝ F E) := by
    exact (mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst).trans
      (by rw [mfderiv_snd, mfderiv_fst]; rfl)
  rw [pullbackMetricCross_inner,Diffeomorph.coe_prodComm]
  erw [hd, SmoothRiemannianMetric.prod_inner, SmoothRiemannianMetric.prod_inner]
  exact add_comm _ _

theorem left_shrinker {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J X}
    {k : SmoothRiemannianMetric L P} {f : C^∞⟮L, P; ℝ⟯} {σ : ℝ}
    (hs : gradientRicciSoliton k f σ) (e : (M × X) ≃ₘ⟮I.prod J, L⟯ P)
    (he : pullbackMetricCross k e = g.prod h) (q : X) :
    ∃ u : C^∞⟮I, M; ℝ⟯, (∀ x, u x = f (e (x,q))) ∧ gradientRicciSoliton g u σ := by
  have hi : pullbackMetricCross k ((Diffeomorph.prodComm J I X M ∞).trans e) = h.prod g := by
    rw [← pullbackMetricCross_trans, he, swap_isometry]
  exact factor_shrinker hs _ hi q

end AncientKRF.Factor
end
