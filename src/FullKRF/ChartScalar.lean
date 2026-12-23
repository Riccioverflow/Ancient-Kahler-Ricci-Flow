import FullKRF.JetScalar
import FullKRF.MarkedChart
import FullKRF.ModelCurvature
import FullKRF.PointedBounds

/-! # Uniform control of the normalized scalar throughout each model chart -/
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

open DifferentialGeometry.Geometry.Curvature.RicciRestriction
open DifferentialGeometry.RicciFlow
variable {m : ℕ} {ε : ℝ} {x : M}

theorem InKahlerModels.absolute_ricci (h : InKahlerModels G J m κ) (z : M)
    (v : TangentSpace (𝓡 n) z) :
    |ricciTensor G z v v| ≤ 2*(n:ℝ)^3*G.inner z v v := by
  apply (abs_ricciTensor_apply_le_finrank_mul_norm G z v).trans
  apply mul_le_mul_of_nonneg_right _ (metric_inner_self_nonneg _ _ _)
  rw [finrank_euclideanSpace_fin]
  change (n:ℝ) * rmNorm G z ≤ _
  exact (mul_le_mul_of_nonneg_left (h.bound z) (Nat.cast_nonneg n)).trans_eq (by ring)

theorem scalarError_nonneg (n : ℕ) : 0 ≤ scalarError n := by
  unfold scalarError
  positivity

namespace ModelChart
omit [SigmaCompactSpace M]
variable (D : ModelChart G J x m κ ε)

theorem pulled_ricci (z : D.C.U) (v : TangentSpace (𝓡 n) z) :
    |ricciTensor D.C.pulled z v v| ≤ 2*(n:ℝ)^3*D.C.pulled.inner z v v := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 1 D.Y := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  unfold PointedComparison.pulled
  rw [ricciTensor_cross,pullbackMetricCross_inner,RicciRestriction.ricciTensor_restrictOpen,
    SmoothRiemannianMetric.restrictOpen_inner,mfderiv_subtype_val_apply]
  exact D.model.absolute_ricci _ _

theorem scale_estimate (he : ε ≤ 1/2) (hn : (n:ℝ)*ε ≤ 1/2)
    (z : D.C.U) :
    |metricScalarAt G z.val / metricScalarAt G x - 1| ≤ scalarError n * ε := by
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold (𝓡 n) 1 D.Y := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  have hη := D.C.positive
  have hd : 2 ≤ ⌊D.η⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [le_inv_comm₀ (by norm_num) hη]
    norm_num
    linarith [D.le]
  have hb (y : D.C.U) : D.C.errorSq y ≤ D.η^2 :=
    (le_add_of_nonneg_left (D.C.complexSq_nonneg _ _ _)).trans (D.error y)
  have h := jet_scalar D.C.reference D.C.pulled z hη.le (by linarith [D.le])
    ((mul_le_mul_of_nonneg_left D.le (Nat.cast_nonneg n)).trans hn)
    (fun j hj => D.C.derivative hb z j (hj.trans hd)) (D.pulled_ricci z)
  unfold PointedComparison.pulled PointedComparison.reference at h
  rw [metricScalar_cross,metricScalarAt_restrictOpen,metricScalarAt_restrictOpen,
    D.model.1,metricScalarAt_scaleMetric,abs_sub_comm,mul_comm,← div_eq_mul_inv] at h
  exact h.trans (mul_le_mul_of_nonneg_left D.le (scalarError_nonneg n))

end ModelChart

variable {y z : M}
theorem common_ratio {x y z δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : δ ≤ 1/2) (ha : |z/x - 1| ≤ δ) (hb : |z/y - 1| ≤ δ) :
    0 < z ∧ |y/x - 1| ≤ 4*δ := by
  have hδ := (abs_nonneg _).trans hb
  have h₀ : 1/2 ≤ z/y := by linarith [(abs_le.mp hb).1]
  have hz : 0 < z := (div_pos_iff_of_pos_right hy).mp (by linarith)
  refine ⟨hz,?_⟩
  have hu : |z/x - z/y| ≤ δ + δ := by
    simpa using (abs_sub_le (z/x) 1 (z/y)).trans (add_le_add ha (by rwa [abs_sub_comm]))
  have h₁ : y/x - 1 = (z/x - z/y) / (z/y) := by field_simp
  rw [h₁,abs_div,abs_of_pos (div_pos hz hy)]
  exact (div_le_iff₀ (div_pos hz hy)).mpr (hu.trans (by nlinarith))

namespace MarkedChart
omit [SigmaCompactSpace M]
variable (P : MarkedChart G J x m κ ε) (Q : MarkedChart G J y m κ ε)

theorem overlap_scales (he : ε ≤ 1/2) (hn : (n:ℝ)*ε ≤ 1/2)
    (hs : scalarError n * ε ≤ 1/2) (hz : z ∈ P.W ∩ Q.W) :
    0 < metricScalarAt G z ∧
    |metricScalarAt G z / metricScalarAt G x - 1| ≤ scalarError n * ε ∧
    |metricScalarAt G z / metricScalarAt G y - 1| ≤ scalarError n * ε ∧
    |metricScalarAt G y / metricScalarAt G x - 1| ≤ 4 * (scalarError n * ε) := by
  obtain ⟨⟨hp,_⟩,⟨hq,_⟩⟩ := hz
  have h₁ := P.D.scale_estimate he hn ⟨z,hp⟩
  have h₂ := Q.D.scale_estimate he hn ⟨z,hq⟩
  have h := common_ratio P.D.positive Q.D.positive hs h₁ h₂
  exact ⟨h.1,h₁,h₂,h.2⟩

end MarkedChart

end Paper
end AncientKRF
end
