import KRFInfinity.Mapped
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

universe u
namespace AncientKRF
namespace Infinity
variable {n : ℕ} [NeZero n]
attribute [local instance] Eternal.rankPos
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {J : TangentJ (𝓡 n) M} {κ A : ℝ}

variable {Z : Type u} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Z]
  [IsManifold (𝓡 n) ∞ Z] [T2Space Z] [SigmaCompactSpace Z] [T2Space (TangentBundle (𝓡 n) Z)]
  [ConnectedSpace Z] {g : SmoothRiemannianMetric (𝓡 n) Z}
  {D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) Z M ∞}
  {φ : ℕ → ℕ}
omit [T2Space (TangentBundle (𝓡 n) M)] in
theorem limit_scalar [ConnectedSpace M] (B : Train J κ) (hc : RiemannianMetricComplete g)
    (o : Z) (h : CloseAtZero B g o D φ) (hφ : StrictMono φ)
    (R : ℝ → Z → ℝ) (ha : 0 < A)
    (lim : ∀ s ∈ Set.Ioo (-A) A, ∀ x : Z,
      Tendsto (fun i => (B.term (φ i)).scalar s (D i x)) atTop (𝓝 (R s x))) :
    R 0 o = 1 ∧ ∀ s ∈ Set.Ioo (-A) A, ∀ x, 0 ≤ R s x ∧ R s x ≤ 1 := by
  constructor
  · have z := lim 0 ⟨neg_neg_of_pos ha,ha⟩ o
    simp only [h.1] at z
    exact tendsto_nhds_unique z (B.at_center.comp hφ.tendsto_atTop)
  intro s hs x
  have H := lim s hs x
  refine ⟨ge_of_tendsto H (Eventually.of_forall fun i => (B.bound _ _ _).1),?_⟩
  let r := (riemannianEDistOf g o x).toReal + 1
  have hr : 0 < r := by unfold r; positivity
  have hx : x ∈ riemannianBallOf g o r := by
    change riemannianEDistOf g o x < ENNReal.ofReal r
    exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr (lt_add_one _)
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  apply le_of_tendsto H
  filter_upwards [mapped B hc o h r hr,
    hφ.tendsto_atTop.eventually (B.control s (2*r+1) (by positivity) hb)]
      with i hi hj using (hj _ (hi _ hx)).le

end Infinity
end AncientKRF
