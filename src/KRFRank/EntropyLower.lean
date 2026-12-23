import KRFRank.LogSobolev
import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction

/-! # A lower bound on Perelman's entropy with sharp Einstein normalization -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


local notation "dimR" => (Module.finrank ℝ E : ℝ)
variable {k : ℝ} [BoundarylessManifold I M]

omit [I.Boundaryless] [CompactSpace M] in
theorem trace_ricci_lower (hRic : ∀ x w, k * g.inner x w w ≤ ricciTensor g x w w)
    (x : M) : dimR * k ≤ metricScalarAt g x := by
  obtain ⟨b,hb⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis g x
  have hn : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := by
    exact ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
      (by rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H x)).finrank_eq
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal g b hb]
  calc
    _ = ∑ _ : Fin (Module.finrank ℝ (TangentSpace I x)), k := by simp [hn]
    _ ≤ _ := Finset.sum_le_sum fun i _ => by simpa [hb] using hRic x (b i)

theorem rayleigh_lower {v : M → ℝ} (hv : Smooth v) (hm : (∫ x, v x ^ 2 ∂μg g) = 1)
    (hRic : ∀ x w, k * g.inner x w w ≤ ricciTensor g x w w) :
    (∫ x, 4 * gradSq g v x ∂μg g) + (dimR * k - meanScalarCurvature g) ≤
      ∫ x, rayleigh g v x ∂μg g := by
  have hi : Integrable (fun x => v x ^ 2) (μg g) := int_of_cont g (hv.continuous.pow 2)
  have hj := (int_of_cont g (gradSq_cont g hv)).const_mul (4:ℝ)
  have hk := hi.const_mul (dimR * k - meanScalarCurvature g)
  have he := integral_mono (hj.add hk) (int_of_cont g (rayleigh_cont g hv))
    (fun x => add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub (trace_ricci_lower hRic x) le_rfl) (sq_nonneg (v x))))
  simp only [Pi.add_apply] at he
  rw [integral_add hj hk,integral_const_mul (dimR * k - meanScalarCurvature g),hm,mul_one] at he
  exact he

theorem mu_lower [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
    (hk : 0 < k) (hτ : 0 < τ)
    (hRic : ∀ x w, k * g.inner x w w ≤ ricciTensor g x w w) :
    (↑(ceiling g τ - τ * meanScalarCurvature g + dimR/2 * (1 + Real.log (2*τ*k))) : EReal)
      ≤ muSmooth g τ := by
  apply le_mu
  intro v hv hp hm
  rw [cost_eq hv hp hm]
  have hl := log_sobolev_square hv hp hm hk hτ hRic
  have hr := mul_le_mul_of_nonneg_left (rayleigh_lower hv hm hRic) hτ.le
  linarith only [hl,hr]


end AncientKRF.EntropyRigidity
end
