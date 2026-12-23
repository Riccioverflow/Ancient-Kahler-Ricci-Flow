import KRFRank.RadialInverse
import KRFRank.SampledRise

/-! # Coordinates for the time-one map about a stationary point -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

open EntropyRigidity

variable {φ : E → M} {ψ : M → E} {R : E → E}

def localStep (g : SmoothRiemannianMetric I₁ M) (f : SF) (φ : E → M) (ψ : M → E) :=
  ψ ∘ rise g f 1 ∘ φ

structure RiseChart (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M)
    (φ : E → M) (ψ : M → E) : Prop where
  chart : RadialChart g x φ
  zero : ψ x = 0
  reg : ContMDiffAt I₁ I₁ ∞ ψ x
  left : ∀ᶠ z in 𝓝 (0:E), ψ (φ z) = z
  right : ∀ᶠ y in 𝓝 x, φ (ψ y) = y
  fixed : gradFun g f x = 0

omit [T2Space M] [CompactSpace M] [CompleteSpace E] in
theorem rise_chart (he : RadialChart g x φ) (hx : gradFun g f x = 0) :
    ∃ ψ, RiseChart g f x φ ψ := by
  obtain ⟨ψ,hs,hl⟩ := he.inverse
  refine ⟨ψ,he,by rw [← he.center]; exact hl.self_of_nhds,hs.self_of_nhds,hl,?_,hx⟩
  filter_upwards [he.images _ hl] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact congrArg φ hz

omit [T2Space M] [CompactSpace M] [CompleteSpace E] in
theorem RiseChart.to_center (h : RiseChart g f x φ ψ) : Tendsto ψ (𝓝 x) (𝓝 0) := by
  simpa only [h.zero] using h.reg.continuousAt.tendsto

omit [T2Space M] [CompactSpace M] [CompleteSpace E] in
theorem RiseChart.from_center (h : RiseChart g f x φ ψ) : Tendsto φ (𝓝 0) (𝓝 x) := by
  simpa only [h.chart.center] using h.chart.smooth.self_of_nhds.continuousAt.tendsto

theorem RiseChart.step_zero (h : RiseChart g f x φ ψ) : localStep g f φ ψ 0 = 0 := by
  simp only [localStep,Function.comp_apply,h.chart.center,rise_fixed h.fixed,h.zero]

theorem RiseChart.regular (h : RiseChart g f x φ ψ) :
    ContDiffAt ℝ ∞ (localStep g f φ ψ) 0 := by
  apply contMDiffAt_iff_contDiffAt.mp
  have hs := (rise_smooth g f 1).contMDiffAt.comp 0 h.chart.smooth.self_of_nhds
  exact ContMDiffAt.comp 0 (by
    rw [Function.comp_apply,h.chart.center,rise_fixed h.fixed]
    exact h.reg) hs

theorem RiseChart.semiconjugacy (h : RiseChart g f x φ ψ) :
    φ ∘ localStep g f φ ψ =ᶠ[𝓝 (0:E)] rise g f 1 ∘ φ := by
  have hr : Tendsto (rise g f 1) (𝓝 x) (𝓝 x) := by
    simpa only [rise_fixed h.fixed] using ((rise_smooth g f 1).continuous.continuousAt (x := x)).tendsto
  exact (hr.comp h.from_center).eventually h.right

theorem RiseChart.stationary (h : RiseChart g f x φ ψ) :
    ∀ᶠ q in 𝓝 (0:E), gradFun g f (φ q) = 0 → localStep g f φ ψ q = q := by
  filter_upwards [h.left] with q hq hc
  simp only [localStep,Function.comp_apply,rise_fixed hc,hq]


end AncientKRF.Soliton.Hamiltonian
end
