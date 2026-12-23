import KRFInfinity.Injectivity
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
def CloseAtZero (B : Train J κ) (g : SmoothRiemannianMetric (𝓡 n) Z) (o : Z)
    (D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) Z M ∞) (φ : ℕ → ℕ) : Prop :=
  (∀ i, D i o = B.center (φ i)) ∧ ∀ K : Set Z, IsCompact K → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ i in atTop, Volume.Close g ((B.term (φ i)).metric 0) (D i) K δ

omit [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace Z] in
theorem mapped (B : Train J κ) (hc : RiemannianMetricComplete g) (o : Z)
    (h : CloseAtZero B g o D φ) (R : ℝ) (hr : 0 < R) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf g o R,
      D i x ∈ riemannianBallOf ((B.term (φ i)).metric 0) (B.center (φ i)) (2*R+1) := by
  filter_upwards [h.2 _ (hc.closedEBall_isCompact o R) 1 zero_lt_one] with i hi
  intro x hx
  have hc := Metric.Comparison.edistOf_map_le_of_metric_upper_on_ball g
    ((B.term (φ i)).metric 0) (D i) o x hr (show (0 : ℝ) < 2 by norm_num) hi.1
    (by
      intro z hz v
      have q := le_of_abs_le ((hi.2 z hz).2 v)
      linarith [metric_inner_self_nonneg g z v]) hx
  rw [h.1] at hc
  refine lt_of_le_of_lt (hc.trans (mul_le_mul_of_nonneg_left (le_of_lt hx) bot_le)) ?_
  rw [← ENNReal.ofReal_mul (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

end Infinity
end AncientKRF
