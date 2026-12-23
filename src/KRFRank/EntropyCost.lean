import KRFRank.EntropyTest

/-! # Decomposition of the entropy cost about the uniform density -/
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


def relative (g : SmoothRiemannianMetric I M) (u : M → ℝ) : ℝ :=
  ∫ x, u x * Real.log (u x * surfaceArea g) ∂μg g

def rayleigh (g : SmoothRiemannianMetric I M) (v : M → ℝ) (x : M) : ℝ :=
  4 * gradSq g v x + (metricScalarAt g x - meanScalarCurvature g) * (v x)^2

omit [I.Boundaryless] [CompleteSpace E] in
theorem relative_nonneg [Nonempty M] {u : M → ℝ} (hu : Continuous u)
    (hp : ∀ x, 0 ≤ u x) (hm : (∫ x, u x ∂μg g) = 1) :
    0 ≤ relative g u := by
  let : IsFiniteMeasure (μg g) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have h := (integral_mul_log_ge_mul_log_integral (μg g) hu hp).1
  rw [hm,Real.log_one,mul_zero] at h
  exact h

theorem rayleigh_cont (g : SmoothRiemannianMetric I M) {v : M → ℝ} (hv : Smooth v) :
    Continuous (rayleigh g v) :=
  (continuous_const.mul (gradSq_cont g hv)).add
    (((metricScalar_smooth g).continuous.sub continuous_const).mul (hv.continuous.pow 2))

theorem cost_eq [Nonempty M] {v : M → ℝ} (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (hm : (∫ x, v x ^ 2 ∂μg g) = 1) :
    cost g τ v = ceiling g τ + τ * (∫ x, rayleigh g v x ∂μg g) -
      relative g (fun x => v x ^ 2) := by
  let c := τ * meanScalarCurvature g + Real.log (surfaceArea g)
  have hV := surfaceArea_pos g
  have h₁ : Integrable (fun x => v x ^ 2) (μg g) := int_of_cont g (hv.continuous.pow 2)
  have h₂ := int_of_cont g (rayleigh_cont g hv)
  have h₃ : Integrable (fun x => v x ^ 2 * Real.log (v x ^ 2 * surfaceArea g)) (μg g) :=
    int_of_cont g ((hv.continuous.pow 2).mul (((hv.continuous.pow 2).mul continuous_const).log
      (fun x => (mul_pos (pow_pos (hp x) 2) hV).ne')))
  have he (x : M) : 4*τ * gradSq g v x + τ * metricScalarAt g x * (v x)^2 -
      (v x)^2 * Real.log ((v x)^2) =
      c * v x ^ 2 + τ * rayleigh g v x - v x ^ 2 * Real.log (v x ^ 2 * surfaceArea g) := by
    rw [Real.log_mul (pow_pos (hp x) 2).ne' hV.ne',rayleigh]
    unfold c
    ring
  have h₄ : Integrable (fun x => c * v x ^ 2 + τ * rayleigh g v x) (μg g) :=
    (h₁.const_mul c).add (h₂.const_mul τ)
  unfold cost
  simp_rw [he]
  rw [integral_sub h₄ h₃,integral_add (h₁.const_mul c) (h₂.const_mul τ),
    integral_const_mul,integral_const_mul,hm,mul_one,ceiling,relative]
  unfold c
  ring

theorem mu_bound [Nonempty M] {v : M → ℝ} (hv : Smooth v) (hp : ∀ x, 0 < v x)
    (hm : (∫ x, v x ^ 2 ∂μg g) = 1) :
    muSmooth g τ ≤ (↑(ceiling g τ + τ * (∫ x, rayleigh g v x ∂μg g)) : EReal) := by
  apply (mu_le_cost hv hp hm).trans
  rw [EReal.coe_le_coe_iff,cost_eq hv hp hm]
  exact sub_le_self _ (relative_nonneg (hv.continuous.pow 2) (fun _ => sq_nonneg _) hm)

end AncientKRF.EntropyRigidity
end
