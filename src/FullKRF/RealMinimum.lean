import FullKRF.RealData
import KRFPast.Inclusive
import FullKRF.MeanODE
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

/-! # Sharp scalar bound at a persistent minimum of a real ancient solution -/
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
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Operator

variable [NeZero n]

theorem minimum_growth (F : AncientFlow (𝓡 n) M) (ht : t < 0) (x : M)
    (hm : IsLocalMin (F.S.scalar t) x) :
    ∃ d, HasDerivAt (fun s => F.S.scalar s x) d t ∧
      2 * (1 / (n:ℝ)) * F.S.scalar t x ^ 2 ≤ d := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let G := Metric.Family.flowG F.S
  have hr := (smoothOfSolution F.S F.onPast).scalarRegular
  have hspace := hr.scalar_space t ht.le
  have hgrad := hr.scalar_grad t ht.le x
  have hl : 0 ≤ Family.laplacianAt G t (F.S.scalar t) x :=
    Family.laplacian_nonnegative_at_spatial_min_family G t hm (hspace x)
      (Eventually.of_forall hspace) hgrad
  have he := scalarEvolutionEquationOn_of_isSolutionOn F.S F.onPast ⟨t,ht⟩ x
  refine ⟨Family.laplacianAt G t (F.S.scalar t) x + 2 * Metric.Family.ricciNorm F.S t x,
    he.hasDerivAt (Iic_mem_nhds ht), ?_⟩
  rw [mul_assoc]
  have hric := ricciNorm_ge_scalar_sq_div_finrank F.S t x
  rw [finrank_euclideanSpace_fin] at hric
  exact le_add_of_nonneg_of_le hl (mul_le_mul_of_nonneg_left hric (by norm_num))

/-- An ancient scalar minimum tracked at the same point has the sharp
dimension bound. No positivity assumption is needed. -/
theorem minimum_scalar_bound (F : AncientFlow (𝓡 n) M) {x : M}
    (hm : ∀ s < (0:ℝ), IsLocalMin (F.S.scalar s) x)
    (ht : t < 0) : F.S.scalar t x ≤ (n:ℝ)/2 / |t| := by
  let m := fun r => F.S.scalar (-r) x
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : m (-t) ≤ (n:ℝ)/2 / (-t) := by
    apply mean_from_slope (b := -t+1) _ ⟨neg_pos.mpr ht,lt_add_one _⟩
    intro r hr
    obtain ⟨d,hd,hg⟩ := minimum_growth F (neg_lt_zero.mpr hr.1) x (hm _ (neg_lt_zero.mpr hr.1))
    have dh : HasDerivAt m (-d) r := by
      simpa only [m,mul_neg,mul_one] using! hd.comp r (hasDerivAt_id' r).neg
    refine ⟨_,dh,fun s _ => ?_⟩
    have H : 2 * m r ^ 2 ≤ d * n := by
      change 2 * (F.S.scalar (-r) x)^2 ≤ _
      rw [show 2 * (1/(n:ℝ)) * F.S.scalar (-r) x ^ 2 =
        (2 * F.S.scalar (-r) x ^ 2) / n by ring] at hg
      exact (div_le_iff₀ hn).mp hg
    apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg s),
      sq_nonneg (2*s*m r - (n:ℝ))]
  simpa only [m,neg_neg,abs_of_neg ht] using hu

end Paper
end AncientKRF
end
