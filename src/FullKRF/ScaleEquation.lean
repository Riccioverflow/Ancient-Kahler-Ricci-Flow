import FullKRF.ScaleLocal
import FullKRF.ScaleEarly
import FullKRF.ScaleSteps

/-! # Equation (2.3) with the same radius, time shift and exponential coefficient -/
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
open Factor

/-- For a common sufficiently large constant A, both projections have
the full comparison (2.3). The initial κ belongs to the ambient flow. -/
theorem FlowSplit.equation_2_3 (S : FlowSplit F) (h : F.Noncollapsed κ) (hi : F.IsTypeI) :
    ∃ A₀ ≥ (1:ℝ), ∀ A ≥ A₀,
      (∀ t ≤ 0, ∀ x, F.S.scalar t x ≤ A/(1+|t|)) ∧
      Equation23 S.A.flow A κ S.l ∧ Equation23 S.B.flow A κ S.k := by
  obtain ⟨C,hC,hc⟩ := typeI_scalar_bound hi
  obtain ⟨L,hL,hl⟩ := typeI_long_step S.left S.A.pic.nonneg S.A.typeI
  obtain ⟨R,hR,hr⟩ := typeI_long_step S.right S.B.pic.nonneg S.B.typeI
  let D := max 1 (max (Real.sqrt C) (max ((S.k:ℝ)*L) ((S.l:ℝ)*R)))
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D^2,one_le_pow₀ hd,fun A hA => ?_⟩
  let B := Real.sqrt A
  have h₁ : 1 ≤ A := (one_le_pow₀ hd).trans hA
  have hB : D ≤ B := (Real.le_sqrt (by linarith : 0 ≤ D) (by linarith : 0 ≤ A)).mpr hA
  have he : B^2 = A := Real.sq_sqrt (by linarith)
  have hb := hd.trans hB
  have hs : Real.sqrt C ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans hB)
  have ha : C ≤ A := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg C) hs 2
    rwa [Real.sq_sqrt hC.le,he] at hh
  have hR' (t : ℝ) (ht : t ≤ 0) (x : M) : F.S.scalar t x ≤ A/(1-t) :=
    (hc t ht x).trans (div_le_div_of_nonneg_right ha (by linarith))
  have hv (t : ℝ) (ht : t ≤ 0) (r : ℝ) (hr : 0 < r) := S.early h h₁ hR' ht hr
  refine ⟨fun t ht x => ?_,?_,?_⟩
  · rw [abs_of_nonpos ht,← sub_eq_add_neg]
    exact hR' t ht x
  · rw [← he]
    refine equation23_of_metric S.A.pic.nonneg ?_ hb (hl B hb) ?_
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
    intro t ht r h₀ p
    rw [he]
    exact (hv t ht r h₀ p (Classical.arbitrary S.B.X)).1
  · rw [← he]
    refine equation23_of_metric S.B.pic.nonneg ?_ hb (hr B hb) ?_
    · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB))
    intro t ht r h₀ q
    rw [he]
    exact (hv t ht r h₀ (Classical.arbitrary S.A.X) q).2

end Paper
end AncientKRF
end
