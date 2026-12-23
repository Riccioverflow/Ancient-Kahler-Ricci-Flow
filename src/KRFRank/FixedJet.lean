import KRFRank.FixedModel

/-! # The first and second derivatives in fixed directions -/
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
open TwoPlanes Symmetry DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E



variable {y : fixedComponent A p}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [NeZero Rk] [CompleteSpace E] in
theorem RadialChart.fixed_two (he : RadialChart g x e) (f : C^∞⟮I₁,M;ℝ⟯) (W : Submodule ℝ E) :
    ContDiffAt ℝ 2 (fun v : W => f (e v)) 0 := by
  change ContDiffAt ℝ 2 (((f : M → ℝ) ∘ e) ∘ W.subtypeL) 0
  exact ContDiffAt.comp (0 : W) (he.smooth_two f) W.subtypeL.contDiff.contDiffAt

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [NeZero Rk] [CompleteSpace E] in
theorem RadialChart.fixed_first (he : RadialChart g x e) (f : C^∞⟮I₁,M;ℝ⟯) {W : Submodule ℝ E}
    (v : W) : fderiv ℝ (fun u : W => f (e u)) 0 v = g.inner x (gradFun g f x) (v:E) := by
  change fderiv ℝ (((f : M → ℝ) ∘ e) ∘ W.subtypeL) 0 v = _
  have hc : DifferentiableAt ℝ ((f : M → ℝ) ∘ e) (W.subtypeL (0 : W)) :=
    (he.smooth_two f).differentiableAt (by decide)
  rw [fderiv_comp 0 hc
    W.subtypeL.differentiableAt,ContinuousLinearMap.fderiv]
  exact he.first f v

omit [CompleteSpace E] [CompactSpace M] [ConnectedSpace M] [NeZero Rk] in
theorem RadialChart.fixed_second (he : RadialChart g x e) (f : C^∞⟮I₁,M;ℝ⟯) {W : Submodule ℝ E}
    (v : W) : quadDeriv (fun u : W => f (e u)) 0 v = hessFun g f x (v:E) (v:E) := by
  rw [← quadDeriv_line (he.fixed_two f W),← he.second,← quadDeriv_line (he.smooth_two f)]
  rfl


end AncientKRF.Soliton
end
