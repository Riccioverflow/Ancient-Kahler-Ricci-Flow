import KRFRank.RotationDescent
import KRFRank.MinimumProjection

/-! # Critical points and minimum values in the zero weight directions -/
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
open Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}
variable [CompactSpace M]

theorem RadialChart.kernel_ray (he : RadialChart g p e)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {v : E} (hv : Weight g p v 0) : gradFun g f (e v) = 0 ∧ f (e v) = f p := by
  have hz (s : ℝ) : gradFun g f (e (s • v)) = 0 := by
    apply (critical_iff_fixed hk).mpr
    intro t
    rw [he.equivariant _ (action_isometry hk hs _) (action_fixed hk hp _),map_smul,
      hv.linearization hk hs hp,zero_mul,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
  have hc := critical_path (he.geodesic v).1 hz 1 0
  constructor
  · have h₁ := hz 1
    rw [one_smul] at h₁
    exact h₁
  simpa only [one_smul,zero_smul,he.center] using hc

omit [CompactSpace M] [CompleteSpace E] [T2Space M] in
theorem chart_critical {v : E}
    (hd : ContMDiffAt I₁ I₁ ∞ e v) (hp : gradFun g f (e v) = 0) :
    fderiv ℝ ((f : M → ℝ) ∘ e) v = 0 := by
  have h : mfderiv I₁ Iᵣ ((f : M → ℝ) ∘ e) v = 0 := by
    rw [mfderiv_comp v (f.contMDiff.mdifferentiable (by simp) _)
      (hd.mdifferentiableAt (by simp))]
    apply ContinuousLinearMap.ext
    intro w
    change mvfderiv (I := I₁) (f : M → ℝ) (e v) (mfderiv I₁ I₁ e v w) = 0
    have h₀ : gradientFun g f (e v) = 0 := hp
    rw [← inner_gradientFun,h₀,map_zero]
    rfl
  rw [mfderiv_eq_fderiv] at h
  exact h

theorem RadialChart.project_min (he : RadialChart g p e)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    {P : E →L[ℝ] E} (hid : ∀ u, P (P u) = P u) (hw : ∀ u, Weight g p (P u) 0)
    (hpos : ∀ v : E, P v = 0 → v ≠ 0 → 0 < hessFun g (signed σ f) p v v) :
    ∀ᶠ q in 𝓝 p, signed σ f q ≤ signed σ f p → f q = f p ∧ gradFun g f q = 0 := by
  let F := (signed σ f : M → ℝ)
  have hc : ∀ᶠ u in 𝓝 0, F (e (P u)) = F (e 0) ∧ fderiv ℝ (F ∘ e) (P u) = 0 := by
    have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa using (P.continuous.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually he.smooth] with u hu
    have h := he.kernel_ray hk hs hp (hw u)
    rw [he.center]
    refine ⟨congrArg (σ * ·) h.2,chart_critical (g := g) (f := signed σ f) hu ?_⟩
    rw [signed_grad,h.1,smul_zero]
  have h := minimum_projection (he.smooth_two (signed σ f)) hid hc
    (fun v hv hn => (hpos v hv hn).trans_eq (he.second _ _).symm)
  filter_upwards [he.images _ h] with q hq
  obtain ⟨u,hu,rfl⟩ := hq
  intro hle
  have heq : u = P u := hu (by rw [Function.comp_apply,Function.comp_apply,he.center]; exact hle)
  rw [heq]
  exact (he.kernel_ray hk hs hp (hw u)).symm

end AncientKRF.Soliton
end
