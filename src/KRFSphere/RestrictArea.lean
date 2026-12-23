import KRFSphere.ExactArea
import KRFSphere.Immersion
import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs

/-! # Exact positive forms restrict to immersed complex submanifolds -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative)

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) M} {B : TangentJ 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₁" => 𝓘(ℝ,E)


variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ,D) Y} {U : TangentJ 𝓘(ℝ,D) Y}
  {h : SmoothRiemannianMetric 𝓘(ℝ,E) M} {f : Y → M}
local notation "I₂" => 𝓘(ℝ,D)
open DifferentialGeometry.DifferentialForm (pullback pullback_apply exteriorDerivative_pullback)

theorem Exact.restrict (hq : Exact q B) (hf : HolomorphicImmersion g U h B f) :
    ∃ Q, Exact Q U := by
  obtain ⟨α,hα⟩ := hq
  refine ⟨q.pullbackOfImmersion f hf.smooth hf.injective_derivative,
    pullback f hf.smooth α,fun x v w => ?_⟩
  rw [← exteriorDerivative_pullback,pullback_apply,
    SmoothRiemannianMetric.pullbackOfImmersion_inner,hf.complex]
  change exteriorDerivative α (f x) (fun i => mfderiv I₂ I₁ f x (![v,w] i)) = _
  rw [show (fun i => mfderiv I₂ I₁ f x (![v,w] i)) =
    ![mfderiv I₂ I₁ f x v,mfderiv I₂ I₁ f x w] by funext i; fin_cases i <;> rfl]
  exact hα _ _ _

end AncientKRF.Sphere.Dolbeault
end
