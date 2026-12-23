import KRFRank.RadialChart
import KRFRank.ChartDescent

/-! # First and second directional derivatives in exponential coordinates -/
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
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}

omit [T2Space M] in
theorem RadialChart.smooth_two (he : RadialChart g p e) (f : C^∞⟮I₁,M;ℝ⟯) :
    ContDiffAt ℝ 2 ((f : M → ℝ) ∘ e) (0:E) :=
  (contMDiffAt_iff_contDiffAt.mp (f.contMDiff.contMDiffAt.comp (0:E)
    he.smooth.self_of_nhds)).of_le (by simp)

omit [T2Space M] in
theorem RadialChart.first (he : RadialChart g p e) (f : C^∞⟮I₁,M;ℝ⟯) (v : E) :
    fderiv ℝ ((f : M → ℝ) ∘ e) 0 v = g.inner p (gradFun g f p) v := by
  let γ (t : ℝ) := e (t • v)
  obtain ⟨hc,_,hv⟩ := he.geodesic v
  have h₀ : γ 0 = p := by simp [γ,he.center]
  have h := (line_derivs (F := (f : M → ℝ) ∘ e) (s := 0) (x := (0:E)) (v := v)
    (by simpa using he.smooth_two f)).1
  simp only [zero_smul,zero_add,Function.comp_apply] at h
  let H (x : M) (z : E) := g.inner x (gradFun g f x) z
  exact (h.unique (potential_deriv g f hc 0)).trans (congrArg₂ H h₀ hv)

theorem RadialChart.second (he : RadialChart g p e) (f : C^∞⟮I₁,M;ℝ⟯) (v : E) :
    quadDeriv ((f : M → ℝ) ∘ e) 0 v = hessFun g f p v v := by
  let γ (t : ℝ) := e (t • v)
  obtain ⟨hc,hg,hv⟩ := he.geodesic v
  have h₀ : γ 0 = p := by simp [γ,he.center]
  have hd : deriv (fun t => f (γ t)) = slopeOn g f γ :=
    funext fun s => (potential_deriv g f hc s).deriv
  let H (x : M) (z : E) := hessFun g f x z z
  rw [← quadDeriv_line (he.smooth_two f)]
  change deriv (deriv (fun t => f (γ t))) 0 = _
  rw [hd,(slope_deriv f hc hg 0).deriv]
  exact congrArg₂ H h₀ hv

omit [T2Space M] in
theorem RadialChart.regular (he : RadialChart g p e) (hn : gradFun g f p ≠ 0) :
    DescendingAt (f : M → ℝ) p := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let v : E := gradFun g f p
  refine regular_descent (E := E) (e := e) (v := -v) f.contMDiff.continuous he.center he.images
    (he.smooth.mono fun _ hu => hu.continuousAt) (he.smooth_two f) ?_
  rw [map_neg,he.first]
  exact neg_neg_of_pos (g.pos p _ hn)

end AncientKRF.Soliton
end
