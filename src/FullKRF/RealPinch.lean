import FullKRF.RealScalar
import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalOperatorBound

/-! # Full curvature norm versus scalar curvature under weak PIC₂ -/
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
omit [SigmaCompactSpace M] in
theorem PIC2.plane_bound (x : M) (h : PIC2 (paperRm G x)) (w v : TangentSpace (𝓡 n) x) :
    paperRm G x w v w v ≤ metricScalarAt G x * G.inner x w w * G.inner x v v := by
  have hr : RealPropagation.RicNonneg G x := h.ricci x
  obtain ⟨e,_,he,_,_,_⟩ := hr.eigenframe
  let T := paperRm G x
  have ha : IsAlgCurvForm T := Eternal.algebraic G x
  have hp : ∀ a b, 0 ≤ T a b a b := h.plane ha
  have hc (y : TangentSpace (𝓡 n) x) :
      T y v w v ^ 2 ≤ T w v w v * T v y v y := by
    have q (a : ℝ) : 0 ≤ T w v w v * (a*a) + 2*T y v w v * a + T y v y v := by
      have hh := hp (a • w + y) v
      rw [ha.add_left,ha.smul_left,ha.add_three,ha.add_three,
        ha.pair_swap w v (a • w) v,ha.pair_swap y v (a • w) v,
        ha.smul_left,ha.smul_left,ha.pair_swap w v y v] at hh
      linarith only [hh]
    have hd := discrim_le_zero q
    unfold discrim at hd
    rw [ha.anti_first v y,ha.anti_last y v v y,neg_neg]
    linarith only [hd]
  let L : TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ := {
    toFun := fun z => T z v w v
    map_add' := fun _ _ => ha.add_left _ _ _ _ _
    map_smul' := fun _ _ => ha.smul_left _ _ _ _ _ }
  have expand (k : TangentSpace (𝓡 n) x →ₗ[ℝ] ℝ) :
      k w = ∑ i, G.inner x w (e i) * k (e i) := by
    have t := congrArg k (e.sum_repr w)
    simp only [map_sum,map_smul,smul_eq_mul,Metric.basis_repr_eq_inner_of_orthonormal G e he] at t
    exact t.symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => G.inner x w (e i)) (fun i => L (e i))
  have hw : ∑ i, G.inner x w (e i) ^ 2 = G.inner x w w := by
    simp only [sq]
    exact (expand (G.inner x w).toLinearMap).symm
  have hu : ∑ i, L (e i) ^ 2 ≤ T w v w v * (metricScalarAt G x * G.inner x v v) := by
    apply le_trans (b := T w v w v * metricRicciAt G x (vec2 v v))
    · rw [← sectional_trace G x v e he,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hc (e i)
    · rw [metricRicciAt_apply_eq_ricciTensor]
      exact mul_le_mul_of_nonneg_left (hr.diag _) (hp _ _)
  rw [← expand L,hw] at hcs
  have hfin : T w v w v ^ 2 ≤ G.inner x w w *
      (T w v w v * (metricScalarAt G x * G.inner x v v)) :=
    hcs.trans (mul_le_mul_of_nonneg_left hu (metric_inner_self_nonneg _ _ _))
  change T w v w v ≤ _
  rcases (hp w v).eq_or_lt with heq|hlt
  · rw [← heq]
    exact mul_nonneg (mul_nonneg hr.scalar (metric_inner_self_nonneg _ _ _))
      (metric_inner_self_nonneg _ _ _)
  exact le_of_mul_le_mul_left (by linarith only [hfin]) hlt

omit [SigmaCompactSpace M] in
theorem PIC2.norm_le (x : M) (h : PIC2 (paperRm G x)) :
    rmNorm G x ≤ (n:ℝ) ^ 2 * (18 * metricScalarAt G x) := by
  have hr : RealPropagation.RicNonneg G x := h.ricci x
  have hu := sqrt_normSq0S_metricRm04At_le_of_abs_sectional_le G x hr.scalar (by
    intro v w
    have ha := Eternal.algebraic G x
    have he : metricRm04StandardAt G x v w w v = paperRm G x v w v w :=
      neg_injective (ha.anti_last v w w v)
    rw [he,abs_of_nonneg (h.plane ha _ _)]
    exact h.plane_bound x _ _)
  rw [finrank_euclideanSpace_fin] at hu
  exact hu

end Paper
end AncientKRF
end
