import KRFRank.PeriodicWeights

/-! # Linear bounds for the squared gradient at both ends of the potential range -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open EntropyRigidity

variable [SigmaCompactSpace M]
omit [ConnectedSpace M] in
theorem gradient_weight (hs : gradientRicciSoliton g f 1)
    (he : ∀ y, (1-2*a) * f y - metricScalarAt g y ≤ (1-2*a) * f x - metricScalarAt g x) :
    Weight g x (gradFun g f x) a := by
  apply inner_ext_at g x
  intro v
  obtain ⟨γ,hγ,h₀,hv⟩ := curve_with_velocity g x v
  subst x
  let R : C^∞⟮I₁,M;ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  have hm : IsLocalMax (fun s => (1-2*a) * f (γ s) - R (γ s)) 0 :=
    Eventually.of_forall (fun s => he (γ s))
  have h := hm.hasDerivAt_eq_zero (((potential_deriv g f hγ 0).const_mul (1-2*a)).sub
    (potential_deriv g R hγ 0))
  change (1-2*a) * g.inner (γ 0) (gradFun g f (γ 0)) (mfderiv Iᵣ I₁ γ 0 (1:ℝ)) -
    g.inner (γ 0) (gradientFun g (metricScalarAt g) (γ 0)) (mfderiv Iᵣ I₁ γ 0 (1:ℝ)) = 0 at h
  rw [hv,← differential1FormFun_apply_eq_inner_gradientFun g (metricScalarAt g),
    gradientRicciSoliton_differential_scalar hs] at h
  rw [inner_ricciSharp,map_smul,smul_apply,smul_eq_mul]
  linarith only [h]

theorem WeightBound.gradient_slope (hm : WeightBound g r)
    (hk : IsKahler g J) (hb : StrictBK g J) (hs : gradientRicciSoliton g f 1)
    (hn : hamiltonNormalized g f 1) (ha : a = r ∨ a = -r)
    (hl : ∀ z, a * f p ≤ a * f z) (x : M) :
    gradSq g f x ≤ 2*a * (f x - f p) := by
  let F := fun z => (1-2*a) * f z - metricScalarAt g z
  have hc : Continuous F := (continuous_const.mul f.contMDiff.continuous).sub
    (metricScalar_smooth g).continuous
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hw : Weight g y (gradFun g f y) a := gradient_weight hs (fun z => hy (mem_univ z))
  have hg : gradFun g f y = 0 := by
    by_contra he
    obtain ⟨v,hv,he'⟩ := hw.unit_ricci he
    apply he
    apply soliton_extreme_critical hk hs hb hv
    rcases ha with hh|hh
    · left
      intro w u hu
      rw [he',hh]
      exact (hm.estimate hk hb w u hu).1
    right
    intro w u hu
    rw [he',hh,sub_neg_eq_add]
    exact (hm.estimate hk hb w u hu).2
  have hf : F x ≤ F y := hy (mem_univ x)
  unfold F at hf
  rw [critical_scalar hn hg] at hf
  have h := hn x
  change metricScalarAt g x + gradSq g f x = 1 * f x at h
  linarith only [h,hf,hl y]

end AncientKRF.Soliton
end
