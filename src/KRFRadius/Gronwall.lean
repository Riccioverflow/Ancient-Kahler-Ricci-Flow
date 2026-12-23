import KRFRadial.End
import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.LocalVolume
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallImage
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Radius
theorem curvature_scale (n : ℕ) {R : ℝ} (hr : 0 < R) :
    ∃ K : ℝ, 0 < K ∧ R ≤ Real.pi / Real.sqrt K ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ R →
        gronwallBound 0 (max (Real.sqrt n * K * a^2) 1)
          (Real.sqrt n * K * a^2) 1 ≤ 1/4 := by
  obtain ⟨b,c,hb,hc,h⟩ :=
    exists_gron_smallK (B₀ := (1/4 : ℝ)) (D := 1) (by norm_num) (by norm_num)
  let D := Real.sqrt n * R^2 + 1
  have hD : 0 < D := by unfold D; positivity
  let K := min ((Real.pi / R)^2) (b / D)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K,hk,?_,fun a ha hle => ?_⟩
  · apply (le_div_iff₀ (Real.sqrt_pos.mpr hk)).mpr
    rw [mul_comm]
    apply (le_div_iff₀ hr).mp
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,min_le_left _ _⟩)
  have lt : Real.sqrt n * K * a^2 ≤ b := by
    have hk' : K * D ≤ b := (le_div_iff₀ hD).mp (min_le_right _ _)
    have hp : Real.sqrt n * a^2 ≤ D := by
      unfold D
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ ha hr.le).mpr hle) (Real.sqrt_nonneg _)) zero_le_one
    linarith only [mul_le_mul_of_nonneg_left hp hk.le,hk']
  have z := h (by positivity) lt
  rw [mul_one] at z
  linarith

end Radius
end AncientKRF
