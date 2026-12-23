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
theorem volume_scale (A B : ENNReal) (ha : A ≠ ⊤) (hb : B ≠ ⊤)
    (n : ℕ) (hn : 0 < n) {D κ : ℝ} (hp : 0 < D) (hk : 0 < κ) :
    ∃ s : ℝ, D < s ∧ ENNReal.ofReal D <
      ENNReal.ofReal (s/2) * (ENNReal.ofReal κ * ENNReal.ofReal s ^ n) /
        (A * ENNReal.ofReal (hyperbolicRadialVolume 0 (n-1) s) +
         B * ENNReal.ofReal (hyperbolicRadialVolume 0 (n-1) (s+s))) := by
  let C := A.toReal / ((n-1:ℕ)+1 : ℝ) + B.toReal * (2:ℝ)^n / ((n-1:ℕ)+1 : ℝ)
  obtain ⟨s,hs⟩ := exists_gt (max D (2*D*C/κ))
  have hD := (max_lt_iff.mp hs).1
  have h0 := hp.trans hD
  have hsc := (div_lt_iff₀ hk).mp (max_lt_iff.mp hs).2
  refine ⟨s,hD,?_⟩
  rw [hyperbolicRadialVolume_zero,hyperbolicRadialVolume_zero,Nat.sub_add_cancel hn]
  apply (ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top)
    (Or.inr (ENNReal.ofReal_pos.mpr hp).ne')).mpr
  rw [← ENNReal.ofReal_toReal ha,← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_pow h0.le,← ENNReal.ofReal_mul hk.le,← ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
  rw [show s+s=2*s by ring,mul_pow]
  have w := mul_lt_mul_of_pos_right hsc (pow_pos h0 n)
  unfold C at w
  simp only [div_eq_mul_inv] at w ⊢
  ring_nf at w ⊢
  linarith only [w]

end Radius
end AncientKRF
