import KRFRank.MetricChart
import KRFRank.CriticalTests
import KRFRank.ChartIteration
import KRFRank.TerminalSpace

/-! # The chart differential transports the tests at nearby fixed points -/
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

variable {φ : E → M} {ψ : M → E}

def StepRelation (g : SmoothRiemannianMetric I₁ M) (f : SF) (φ : E → M) (R : E → E)
    (z : E) : Prop :=
  ∀ w : E, chartLinear φ (R z) (fderiv ℝ R z w) =
    stepLinear g f (φ z) (chartLinear φ z w)

theorem RiseChart.differential (h : RiseChart g f x φ ψ) :
    ∀ᶠ z in 𝓝 (0:E), StepRelation g f φ (localStep g f φ ψ) z := by
  let R := localStep g f φ ψ
  have ht : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa only [h.step_zero] using h.regular.continuousAt.tendsto
  filter_upwards [eventually_eventually_nhds.mpr h.semiconjugacy,h.chart.smooth,
    ht.eventually h.chart.smooth,(h.regular.of_le (m := 1) (by simp)).eventually (by simp)] with z hz hz₁ hz₂ hz₃
  intro w
  have he : (mfderiv I₁ I₁ (φ ∘ R) z : E →L[ℝ] E) =
    mfderiv I₁ I₁ (rise g f 1 ∘ φ) z := Filter.EventuallyEq.mfderiv_eq hz
  have hv := DFunLike.congr_fun he w
  erw [mfderiv_comp_apply z (hz₂.mdifferentiableAt (by decide))
      ((hz₃.differentiableAt (by simp)).mdifferentiableAt),
    mfderiv_comp_apply z ((rise_smooth g f 1 (φ z)).mdifferentiableAt (by decide))
      (hz₁.mdifferentiableAt (by decide)),mfderiv_eq_fderiv] at hv
  exact hv

variable [NeZero (Module.finrank ℝ E)] {S : Set M} {d C : ℝ} {k : ℕ}

theorem RiseChart.tests (h : RiseChart g f x φ ψ) (hs : CriticalSubset g f S d k)
    (hx : x ∈ S) (hc : ∀ᶠ z in 𝓝 (0:E), Comparable g (φ z) (chartLinear φ z) C) :
    ∀ᶠ q in 𝓝 (0:E), gradFun g f (φ q) = 0 →
      Band.Terminal (fderiv ℝ (localStep g f φ ψ) q) C k := by
  filter_upwards [hc,h.stationary,h.differential,h.from_center.eventually (hs.isolated x hx)]
    with q hq hf hd hi hv
  exact hq.tests hv (hs.frame _ (hi hv)) (fun w => by
    have he := hd w
    rw [hf hv] at he
    exact he)


end AncientKRF.Soliton.Hamiltonian
end
