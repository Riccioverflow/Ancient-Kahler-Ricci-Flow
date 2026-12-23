import KRFHeight.Compose

/-! # Heat operator on the reciprocal of a positive scalar support -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set Harnack Harnack.Jets Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Family
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {x : M} {f k : ℝ → M → ℝ}
  {a b c t A D L : ℝ}

theorem scalar_comp {φ : ℝ → ℝ}
    (hf : ScalarJet S t x f c)
    (hφ : ∀ᶠ y in 𝓝 (f t x), DifferentiableAt ℝ φ y)
    (hφ' : DifferentiableAt ℝ (deriv φ) (f t x)) :
    ScalarJet S t x (fun s y => φ (f s y))
      (deriv φ (f t x) * c - deriv (deriv φ) (f t x) * slopeSq (S.metric t) (f t) x) := by
  have h := hφ.self_of_nhds.hasDerivAt.comp t hf.eqn.1
  refine ⟨⟨?_,?_⟩,h.differentiableAt.hasDerivAt,?_⟩
  · filter_upwards [hf.reg.first,hf.reg.first.self_of_nhds.continuousAt.eventually hφ] with y hy h₁
    exact h₁.mdifferentiableAt.comp y hy
  · have h₁ := hφ'.mdifferentiableAt.comp x hf.reg.first.self_of_nhds
    apply (h₁.smul_section hf.reg.grad).congr_of_eventuallyEq
    filter_upwards [hf.reg.first,hf.reg.first.self_of_nhds.continuousAt.eventually hφ] with y hy h₂
    exact congrArg (TotalSpace.mk' E y) (gradientFun_comp _ h₂ hy)
  · have he := laplacian_comp_of_eventually_differentiable (metricCov (S.metric t))
      (S.metric t) hφ hφ' hf.reg.first hf.reg.grad
    rw [← hf.eqn.2]
    unfold heat Family.laplacianAt slopeSq
    change deriv (φ ∘ (fun s => f s x)) t -
      laplacian (metricCov (S.metric t)) (S.metric t) (fun y => φ (f t y)) x =
      deriv φ (f t x) * (deriv (fun s => f s x) t -
        laplacian (metricCov (S.metric t)) (S.metric t) (f t) x) - _
    rw [h.deriv,he]
    ring

theorem reciprocal (hf : ScalarJet S t x f c) (hp : 0 < f t x) :
    ScalarJet S t x (fun s y => 4 / f s y)
      (-4 / f t x ^ 2 * c - 8 / f t x ^ 3 * slopeSq (S.metric t) (f t) x) := by
  let φ := fun r : ℝ => 4 / r
  have h (z : ℝ) (hz : 0 < z) : HasDerivAt φ (-4 / z^2) z := by
    refine ((hasDerivAt_const z (4:ℝ)).div (hasDerivAt_id' z) hz.ne').congr_deriv ?_
    ring
  have h' : HasDerivAt (deriv φ) (8 / f t x ^ 3) (f t x) := by
    have d := (hasDerivAt_const (f t x) (-4:ℝ)).div ((hasDerivAt_id' (f t x)).pow 2)
      (pow_ne_zero 2 hp.ne')
    refine (d.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [Pi.pow_apply]
      field_simp
      ring
    · filter_upwards [lt_mem_nhds hp] with y hy
      exact (h y hy).deriv
  have h₁ : ∀ᶠ y in 𝓝 (f t x), DifferentiableAt ℝ φ y := by
    filter_upwards [lt_mem_nhds hp] with y hy
    exact (h y hy).differentiableAt
  have h₂ := scalar_comp hf h₁ h'.differentiableAt
  rw [(h _ hp).deriv,h'.deriv] at h₂
  exact h₂

end AncientKRF.Paper.Orthogonal
end
