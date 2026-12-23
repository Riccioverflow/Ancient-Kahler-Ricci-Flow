import KRFRank.EntropyCost

/-! # Positive rescaling of test functions for the entropy upper bound -/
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


omit [I.Boundaryless] in
theorem rayleigh_smul (g : SmoothRiemannianMetric I M) (v : M → ℝ)
    (a : ℝ) (x : M) : rayleigh g (a • v) x = a^2 * rayleigh g v x := by
  simp only [rayleigh,gradSq,gradientFun_smul,Pi.smul_apply,map_smul,smul_apply,smul_eq_mul]
  ring

omit [I.Boundaryless] [CompleteSpace E] in
theorem normalize [Nonempty M] (g : SmoothRiemannianMetric I M)
    {v : M → ℝ} (hv : Continuous v) (hp : ∀ x, 0 < v x) :
    ∃ a : ℝ, 0 < a ∧ (∫ x, (a • v) x ^ 2 ∂μg g) = 1 := by
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have h₁ : Integrable (fun x => v x ^ 2) (μg g) := int_of_cont g (hv.pow 2)
  have h₂ : Function.support (fun x => v x ^ 2) = univ :=
    eq_univ_of_forall fun x => (pow_pos (hp x) 2).ne'
  let m := ∫ x, v x ^ 2 ∂μg g
  have h : 0 < m := (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) h₁).mpr
    (by rw [h₂]; exact isOpen_univ.measure_pos _ univ_nonempty)
  refine ⟨(Real.sqrt m)⁻¹,by positivity,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,integral_const_mul,inv_pow,Real.sq_sqrt h.le]
  exact inv_mul_cancel₀ h.ne'

theorem normalized_test_bound [Nonempty M]
    {v : M → ℝ} (hv : Smooth v) (hp : ∀ x, 0 < v x) (g : SmoothRiemannianMetric I M) (τ : ℝ) :
    ∃ a : ℝ, 0 < a ∧ muSmooth g τ ≤
      (↑(ceiling g τ + τ * (a * ∫ x, rayleigh g v x ∂μg g)) : EReal) := by
  obtain ⟨c,hc,hm⟩ := normalize g hv.continuous hp
  have hs : Smooth (c • v) := contMDiff_const.mul hv
  have hp' : ∀ x, 0 < (c • v) x := fun x => mul_pos hc (hp x)
  refine ⟨c^2,pow_pos hc 2,?_⟩
  have he := mu_bound (τ := τ) hs hp' hm
  simp_rw [rayleigh_smul,integral_const_mul] at he
  exact he

end AncientKRF.EntropyRigidity
end
