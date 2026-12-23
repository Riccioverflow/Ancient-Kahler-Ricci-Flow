import FullKRF.RealData
import KRFFactor.Volume

/-! # Volume bounds at the Type-I scale -/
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

/-- A lower volume ratio up to the curvature scale. No scalar bound on the
ball is required here. This property is preserved by taking factors. -/
def ScaleVolume (F : AncientFlow (𝓡 n) M) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ t ≤ 0, ∀ p : M, ∀ r : ℝ, 0 < r → r^2 ≤ 1-t →
    ENNReal.ofReal κ * ENNReal.ofReal r ^ n ≤ vol (F.S.metric t) p r

theorem typeI_scalar_bound (hi : F.IsTypeI) :
    ∃ C > (0:ℝ), ∀ t ≤ 0, ∀ x, metricScalarAt (F.S.metric t) x ≤ C / (1-t) := by
  obtain ⟨C,hC,h⟩ := hi
  refine ⟨(n:ℝ)^2*C+1,by positivity,fun t ht x => ?_⟩
  have hu := h t ht x
  rw [abs_of_nonpos ht,← sub_eq_add_neg] at hu
  apply (scalar_le_norm _ _).trans
  rw [finrank_euclideanSpace_fin,add_div,mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans
    (le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith)))

theorem shrink_ball {δ r : ℝ} (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hr : 0 < r) (p : M)
    (h : ENNReal.ofReal κ * ENNReal.ofReal (δ*r) ^ n ≤ vol G p (δ*r)) :
    ENNReal.ofReal (κ * δ^n) * ENNReal.ofReal r ^ n ≤ vol G p r := by
  rw [ENNReal.ofReal_mul hκ.le,ENNReal.ofReal_pow hd.le,mul_assoc,← mul_pow,
    ← ENNReal.ofReal_mul hd.le]
  apply h.trans
  apply MeasureTheory.measure_mono
  exact fun _ hx => lt_of_lt_of_le hx
    (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hr.le hd'))

theorem RealKappa.scaleVolume (h : RealKappa F κ) (hi : F.IsTypeI) :
    ∃ c : ℝ, ScaleVolume F c := by
  obtain ⟨C,hC,hb⟩ := typeI_scalar_bound hi
  let δ := min 1 (Real.sqrt C)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := min_le_left _ _
  have hk := (h.nc 0 le_rfl).1
  refine ⟨κ * δ^n,by positivity,fun t ht p r hr hr' => ?_⟩
  apply shrink_ball hk hd hd' hr
  have hn := h.nc t ht
  have hb' : C / (1-t) ≤ 1 / (δ*r)^2 := by
    have he := pow_le_pow_left₀ hd.le (min_le_right 1 (Real.sqrt C)⁻¹) 2
    rw [inv_pow,Real.sq_sqrt hC.le] at he
    rw [div_le_div_iff₀ (by linarith : 0 < 1-t) (by positivity),
      mul_pow,← mul_assoc,one_mul]
    have hm : C * δ^2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left he hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
    exact (mul_le_of_le_one_left (sq_nonneg _) hm).trans hr'
  have hh := hn.2 p (δ*r) (mul_pos hd hr) (fun x _ => (hb t ht x).trans hb')
  simpa only [finrank_euclideanSpace_fin,vol] using hh

end Paper
end AncientKRF
end
