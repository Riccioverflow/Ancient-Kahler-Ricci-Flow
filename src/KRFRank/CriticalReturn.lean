import KRFRank.SolitonPinching
import KRFRank.ComponentRotation
import KRFRank.CriticalValues

/-! # Every critical point in a nonconstant fixed component has a nonzero returning weight -/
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


omit [ConnectedSpace M] in
theorem fixed_flat_critical (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hx : x ∈ fixedComponent (action hk f t) p)
    (he : ∀ᶠ y in 𝓝 x, y ∈ fixedComponent (action hk f t) p → f y = f x) : gradFun g f x = 0 := by
  have ha := fixed_apply hx
  have h₁ : (mfderiv I₁ I₁ (action hk f t) x (gradFun g f x) : E) = (gradFun g f x : E) := by
    rw [action_grad hk hs]
    exact congrArg (fun y => (gradFun g f y : E)) ha
  obtain ⟨γ,hγ,_,h₀,hv,hfix⟩ := fixed_geodesic hc (action hk f t) (action_isometry hk hs t)
    ha (gradFun g f x) h₁
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := h₀ ▸ (hγ.continuous.tendsto 0)
  have hl : IsLocalMin ((f : M → ℝ) ∘ γ) 0 := by
    filter_upwards [ht.eventually he] with r hr
    change f (γ 0) ≤ f (γ r)
    rw [h₀,hr (fixed_path hx hγ.continuous h₀ hfix r)]
  have hz := path_extremum_any (g := g) hγ (Or.inl hl)
  let G (y : M) (v : E) := g.inner y (gradFun g f y) v
  have hd : G (γ 0) (mfderiv 𝓘(ℝ,ℝ) I₁ γ 0 1) = G x (gradFun g f x) := congrArg₂ G h₀ hv
  by_contra hn
  exact (g.pos x _ hn).ne' (hd.symm.trans hz)



end AncientKRF.Soliton
end
