import FullKRF.PowerPullback

/-! # The volume factor and the two integrated inequalities of (3.1) -/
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
open MeasureTheory
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩


def vol (G : SmoothRiemannianMetric (𝓡 n) M) : ℝ :=
  (riemannianVolumeMeasure (𝓡 n) M G).real univ

/-- In the application, s is the scalar curvature of the factor and
s times the metric is its scalar-one normalization. -/
theorem vol_normalization (G : SmoothRiemannianMetric (𝓡 n) M) (hd : 2*l = n)
    (s : ℝ) (hs : 0 < s) : vol G = vol (scaleMetric s hs G) * (s^l)⁻¹ := by
  unfold vol Measure.real
  rw [volume_scale_apply,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg s),finrank_euclideanSpace_fin,
    show (Real.sqrt s)^n = s^l by rw [← hd,pow_mul,Real.sq_sqrt hs.le]]
  field_simp

theorem period_estimate [CompactSpace M] (k : IsKahler G J) (hd : 2*l = n)
    (h : IsKahler H K) (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) {m : ℕ} (hl : l ≤ m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (he : ∀ x v w, G.inner x v v ≤ 1 → G.inner x w w ≤ 1 →
      |pull (n := n) H K f x v w - form G J x v w| ≤ δ) :
    (1 - cost m * δ) * vol G ≤ period k hd H K f ∧
      period k hd H K f ≤ (1 + cost m * δ) * vol G := by
  let μ := riemannianVolumeMeasure (𝓡 n) M G
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  let u (x : M) := density k hd x (pull H K f x)
  have hu : Integrable u μ := pull_integrable k hd h hf
  have hb (x : M) : 1 - cost m * δ ≤ u x ∧ u x ≤ 1 + cost m * δ := by
    have hb := abs_le.mp (density_error k hd x (pull H K f x) hl hδ hδ' (he x))
    unfold u
    constructor <;> linarith only [hb.1,hb.2]
  have hc (c : ℝ) : (∫ _x, c ∂μ) = c * vol G := by
    rw [integral_const,smul_eq_mul,mul_comm]
    rfl
  rw [← hc,← hc]
  exact ⟨integral_mono (integrable_const _) hu (fun x => (hb x).1),
    integral_mono hu (integrable_const _) (fun x => (hb x).2)⟩

end FormPower

end Paper
end AncientKRF
end
