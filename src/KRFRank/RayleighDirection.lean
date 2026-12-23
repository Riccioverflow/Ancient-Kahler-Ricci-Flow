import KRFRank.EntropyCost
import KRFRank.ScalarDeviation

/-! # A negative direction for the shifted scalar-curvature quadratic form -/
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


def trial (q : M → ℝ) (a : ℝ) (x : M) := 1 + a * q x

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] in
theorem trial_smooth {q : M → ℝ} (hq : Smooth q) (a : ℝ) :
    Smooth (trial q a) := contMDiff_const.add (contMDiff_const.mul hq)

omit [I.Boundaryless] in
theorem trial_pointwise (g : SmoothRiemannianMetric I M) (a : ℝ) (x : M) :
    rayleigh g (trial (deviation g) a) x =
      deviation g x + (2*a) * deviation g x ^ 2 + a^2 * rayleigh g (deviation g) x := by
  have hd : MDifferentiableAt I 𝓘(ℝ,ℝ) (a • deviation g) x :=
    ((show Smooth (a • deviation g) from contMDiff_const.mul (deviation_smooth g)).mdifferentiable
      (by simp)) x
  have h : gradientFun g (trial (deviation g) a) x = a • gradientFun g (deviation g) x :=
    (gradientFun_add g (mdifferentiableAt_const (c := (1:ℝ))) hd).trans (by
      rw [gradientFun_const,zero_add,gradientFun_smul])
  unfold rayleigh gradSq
  simp only [h,map_smul,smul_apply,smul_eq_mul]
  unfold trial deviation
  ring

theorem trial_integral [Nonempty M] (g : SmoothRiemannianMetric I M) (a : ℝ) :
    (∫ x, rayleigh g (trial (deviation g) a) x ∂μg g) =
      2*a * (∫ x, deviation g x ^ 2 ∂μg g) +
      a^2 * (∫ x, rayleigh g (deviation g) x ∂μg g) := by
  have hv := deviation_smooth g
  have hi := int_of_cont g hv.continuous
  have hj : Integrable (fun x => deviation g x ^ 2) (μg g) := int_of_cont g (hv.continuous.pow 2)
  have hk := int_of_cont g (rayleigh_cont g hv)
  have h₁ : Integrable (fun x => deviation g x + (2*a) * deviation g x ^ 2) (μg g) :=
    hi.add (hj.const_mul _)
  simp_rw [trial_pointwise]
  rw [integral_add h₁ (hk.const_mul _),integral_add hi (hj.const_mul _),
    integral_const_mul,integral_const_mul,deviation_integral,zero_add]

theorem negative_direction [Nonempty M]
    (hn : ¬ ∀ x y, metricScalarAt g x = metricScalarAt g y) :
    ∃ v : M → ℝ, Smooth v ∧ (∀ x, 0 < v x) ∧ (∫ x, rayleigh g v x ∂μg g) < 0 := by
  obtain ⟨a,ha,hn'⟩ := small_variation (deviation_smooth g).continuous (variance_pos hn)
    (∫ x, rayleigh g (deviation g) x ∂μg g)
  exact ⟨_,trial_smooth (deviation_smooth g) a,ha,(trial_integral g a).trans_lt hn'⟩

end AncientKRF.EntropyRigidity
end
