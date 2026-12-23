import KRFRank.SquareProjection

/-! # The gradient square bounds the absolute potential gap near a critical level -/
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


open EntropyRigidity Newton


variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

theorem signed_control (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (σ : ℝ) :
    ∃ c > (0:ℝ), ∀ᶠ x in 𝓝 p, c * (σ * (f x - f p)) ≤ gradSq g f x := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨A,hA⟩ := radial_chart hc p
  obtain ⟨P,hid,hk',hP⟩ := square_projector hs hp
  let Q := Newton.gradNormSq g f
  have hG : Q p = 0 := (square_critical hs hp).1
  obtain ⟨c,hc',hle⟩ := minimum_comparison (hA.smooth_two Q)
    (hA.smooth_two (signed σ f)) hid (by
      have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa using (P.continuous.continuousAt (x := 0)).tendsto
      filter_upwards [ht.eventually hA.smooth] with u hu
      obtain ⟨hq,hv⟩ := hA.kernel_ray hk hs hp (hk' u)
      obtain ⟨h₁,h₂⟩ := square_critical hs hq
      simp only [Function.comp_apply,hA.center,hG]
      refine ⟨h₁,chart_critical (g := g) (f := Q) hu h₂,
        congrArg (σ * ·) hv,chart_critical (g := g) (f := signed σ f) hu ?_⟩
      rw [signed_grad,hq,smul_zero])
    (fun v hv hv' => (hP v hv hv').trans_eq (hA.second _ _).symm)
  refine ⟨c,hc',?_⟩
  filter_upwards [hA.images _ hle] with x hx
  obtain ⟨v,hv,rfl⟩ := hx
  simp only [Function.comp_apply,hA.center,hG,sub_zero] at hv
  rw [mul_sub σ]
  exact hv

theorem critical_control (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 p, |f x - f p| ≤ C * gradSq g f x := by
  obtain ⟨a,ha,h₁⟩ := signed_control hk hs hp 1
  obtain ⟨b,hb,h₂⟩ := signed_control hk hs hp (-1)
  refine ⟨max a⁻¹ b⁻¹,lt_max_of_lt_left (inv_pos.mpr ha),?_⟩
  filter_upwards [h₁,h₂] with x hu hv
  rw [one_mul] at hu
  rw [neg_one_mul] at hv
  have hq := gradSq_nonneg g f x
  apply abs_le'.mpr
  exact ⟨(le_inv_mul_iff₀ ha |>.mpr hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq),
    (le_inv_mul_iff₀ hb |>.mpr hv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)⟩

end AncientKRF.Soliton
end
