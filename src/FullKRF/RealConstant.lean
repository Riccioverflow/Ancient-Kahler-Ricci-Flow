import FullKRF.RealMinimum
import FullKRF.RealPinch
import FullKRF.TypeOrder

/-! # Ancient κ-solutions with spatially constant scalar curvature -/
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
theorem RealKappa.typeI_of_scalar_constant (h : RealKappa F κ)
    (hs : ∀ r < (0 : ℝ), ∀ x y, F.S.scalar r x = F.S.scalar r y) : F.IsTypeI := by
  obtain ⟨B,hB,hb⟩ := h.bounded
  refine ⟨1 + B + 9 * (n:ℝ) ^ 3,by positivity,?_⟩
  intro r hr x
  rw [le_div_iff₀ (by positivity : 0 < 1 + |r|),mul_add,mul_one]
  suffices he : rmNorm (F.S.metric r) x * |r| ≤ 9 * (n:ℝ) ^ 3 by
    linarith only [hb r hr x,he]
  rcases hr.eq_or_lt with rfl|hr
  · rw [abs_zero,mul_zero]
    positivity
  have hu := (h.pic r hr.le x).norm_le x
  by_cases hn : n = 0
  · rw [show (n:ℝ) = 0 by exact_mod_cast hn] at hu ⊢
    norm_num at hu ⊢
    exact mul_nonpos_of_nonpos_of_nonneg hu (abs_nonneg r)
  let : NeZero n := ⟨hn⟩
  have hm : ∀ t < (0:ℝ), IsLocalMin (F.S.scalar t) x :=
    fun t ht => Eventually.of_forall (fun y => (hs t ht x y).le)
  have hpos := abs_pos.mpr hr.ne
  have hl := (le_div_iff₀ hpos).mp (minimum_scalar_bound F hm hr)
  change metricScalarAt (F.S.metric r) x * |r| ≤ (n:ℝ)/2 at hl
  exact (mul_le_mul_of_nonneg_right hu hpos.le).trans (by
    linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))])

theorem RealKappa.order_of_scalar_constant [ConnectedSpace M] (h : RealKappa F κ)
    (hs : ∀ r < (0 : ℝ), ∀ x y, F.S.scalar r x = F.S.scalar r y) (p : M) :
    Finite (FundamentalGroup M p) ∧
      (Nat.card (FundamentalGroup M p) : ℝ) ≤ commonBound n κ :=
  h.typeI_order (h.typeI_of_scalar_constant hs) p

end Paper
end AncientKRF
end
