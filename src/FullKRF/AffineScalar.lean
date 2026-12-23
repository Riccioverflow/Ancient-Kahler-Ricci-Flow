import FullKRF.ModelAffine
import FullKRF.NullTrace

/-! # Exact scalar profile from a single Ricci eigenbasis for the affine evolution -/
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

open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.TensorField.Coordinates

/-- A single list of eigenvalues works for the entire ancient interval. -/
theorem AffineEvolution.profile (h : AffineEvolution F) (x : M) :
    ∃ b : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ,
      (∀ i, 0 ≤ b i) ∧ ∑ i, b i = F.S.scalar 0 x ∧
      ∀ t ≤ (0:ℝ), F.S.scalar t x = ∑ i, b i / (1-2*t*b i) := by
  obtain ⟨e,b,he,hr,hb,hs⟩ := (h.nonneg 0 le_rfl x).eigenframe
  refine ⟨b,hb,hs,?_⟩
  intro t ht
  let w := fun i => 1-2*t*b i
  have hw (i) : 0 < w i := sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht) (hb i))
    zero_lt_one)
  have hR (i j) : ricciTensor (F.S.metric 0) x (e i) (e j) = if i = j then b i else 0 := by
    rw [← inner_ricEndoRaisedFib,hr,map_smul,smul_apply,smul_eq_mul,he]
    split <;> simp
  have hg (i j) : (F.S.metric t).inner x (e i) (e j) = if i = j then w i else 0 := by
    rw [h t ht,he,hR]
    split <;> simp [w]
  change metricScalarAt (F.S.metric t) x = _
  rw [metricScalarAt_eq_sum_ricciTensor_diagonal _ e (fun i => (w i)⁻¹)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [h.ricci ht,hR,ite_eq_left rfl,inv_mul_eq_div]
  intro i j
  constructor
  · simp only [diagonalInvMetric,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,hg]
    split <;> simp [(hw i).ne']
  · simp only [diagonalInvMetric,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      ite_true,hg]
    split
    · subst j
      exact mul_inv_cancel₀ (hw i).ne'
    · exact zero_mul _

theorem AffineEvolution.terminal_rate (h : AffineEvolution F) (x : M) :
    ∃ d : ℝ, HasDerivWithinAt (fun t => F.S.scalar t x) d (Iic 0) 0 ∧
      2 * (F.S.scalar 0 x)^2 ≤ (n:ℝ) * d := by
  obtain ⟨b,_,hs,he⟩ := h.profile x
  have h₁ (r : ℝ) : HasDerivAt (fun t : ℝ => r/(1-2*t*r)) (2*r^2) 0 := by
    have hd := (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const r).const_sub 1
    convert (hasDerivAt_const (0:ℝ) r).div hd (by norm_num) using 1
    ring
  refine ⟨∑ i, 2*(b i)^2,?_,?_⟩
  · have h₂ := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h₁ (b i))
    exact h₂.hasDerivWithinAt.congr_of_mem he (mem_Iic.mpr le_rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) => (1:ℝ)) b
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_one,Fintype.card_fin,finrank_euclideanSpace_fin,hs] at hcs
  rw [← Finset.mul_sum]
  linarith only [hcs]

end Paper
end AncientKRF
end
