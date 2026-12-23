import FullKRF.Remark214
import DifferentialGeometry.Geometry.Metric.Pullback.CrossSymmetry

/-! # Metric stretch tending to one for both directions of comparison -/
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
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}

namespace PointedComparison
variable (C)

def Stretch (L : ℝ) : Prop :=
  ∀ (z : C.U) (v : TangentSpace (𝓡 n) z), C.pulled.inner z v v ≤ L^2 * C.reference.inner z v v

theorem stretch_algebra {a v w : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (he : |w - v| ≤ a*v) :
    w ≤ (1+2*a)^2 * v ∧ v ≤ (1+2*a)^2 * w := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have h₃ : v ≤ 2*w := by nlinarith [mul_le_mul_of_nonneg_right ha' hv]
  have h₄ := mul_le_mul_of_nonneg_left h₃ ha
  constructor
  · nlinarith [mul_nonneg ha hv,mul_nonneg (sq_nonneg a) hv]
  · nlinarith [mul_nonneg ha hw,mul_nonneg (sq_nonneg a) hw]

theorem stretches (he : ∀ z : C.U, C.errorSq z ≤ ε^2)
    (hε : (n:ℝ) * ε ≤ 1/2) :
    C.Stretch (1+2*((n:ℝ)*ε)) ∧ C.reverse.Stretch (1+2*((n:ℝ)*ε)) := by
  have ha : 0 ≤ (n:ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) C.positive.le
  have h (z : C.U) (v : TangentSpace (𝓡 n) z) :=
    stretch_algebra (v := C.reference.inner z v v) (w := C.pulled.inner z v v) ha hε
      (by by_cases hv : v = 0
          · simp [hv]
          exact (C.reference.pos _ _ hv).le)
      (by by_cases hv : v = 0
          · simp [hv]
          exact (C.pulled.pos _ _ hv).le)
      (by simpa only [finrank_euclideanSpace_fin] using C.quadratic he z v)
  refine ⟨fun z v => (h z v).1,?_⟩
  intro z v
  have hs : pullbackMetricCross C.pulled C.φ.symm = H.restrictOpen C.V :=
    Metric.Pullback.Diffeomorph.pullbackMetricCross_pullbackMetricCross_symm
      (H.restrictOpen C.V) C.φ.symm
  change (pullbackMetricCross C.reference C.φ.symm).inner z v v ≤
    _ * (H.restrictOpen C.V).inner z v v
  rw [← hs,pullbackMetricCross_inner,pullbackMetricCross_inner]
  exact (h _ _).2

end PointedComparison

end Paper
end AncientKRF
end
