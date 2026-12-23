import KRFRank.FixedCurvature
import KRFRank.RotationComponent

/-! # Restriction of gradients and their Hermitian derivative to a fixed component -/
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
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}


variable {x : M} {A : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M} {t a σ : ℝ}
variable {hk : IsKahler g J}
local notation "Rk" => Module.finrank ℝ E




open Rectangles
variable {y : fixedComponent A p} {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)
local notation "Ik" => 𝓘(ℝ,Vk)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N] {b : SmoothRiemannianMetric (𝓡 k) N} {i : N → M}


open Sphere.Dolbeault

def FixedInclusion.pull (h : FixedInclusion g A b i) (f : C^∞⟮I₁,M;ℝ⟯) : C^∞⟮Ik,N;ℝ⟯ :=
  ⟨fun z => f (i z), f.contMDiff.comp h.regular⟩

variable [T2Space N] [T2Space M] {K : TangentJ (𝓡 k) N}

omit [T2Space M] [T2Space N] in
theorem FixedInclusion.gradient (h : FixedInclusion g A b i)
    (hf : ∀ z, (gradFun g f (i z) : E) ∈ fixedModel A (i z)) (z : N) :
    mfderiv Ik I₁ i z (gradFun b (h.pull f) z) = gradFun g f (i z) := by
  obtain ⟨v,hv⟩ := h.full z _ (hf z)
  have he : gradFun b (h.pull f) z = v := by
    apply Metric.metricFlatLinear_injective b z
    ext w
    change b.inner z (gradFun b (h.pull f) z) w = b.inner z v w
    rw [h.metric z v w,hv]
    refine (inner_gradientFun b (h.pull f) z w).trans (Eq.trans ?_
      (inner_gradientFun g f (i z) (mfderiv Ik I₁ i z w)).symm)
    exact mfderiv_comp_apply (g := (f : M → ℝ)) (f := i) z
      (f.contMDiff.mdifferentiableAt (by decide))
      (h.regular.mdifferentiableAt (by decide)) w
  rw [he]
  exact hv

theorem FixedInclusion.hessian (h : FixedInclusion g A b i)
    (hf : ∀ z, (gradFun g f (i z) : E) ∈ fixedModel A (i z)) (z : N) (v : TangentSpace Ik z) :
    mfderiv Ik I₁ i z (leviCivitaConnection b (gradG b (h.pull f)) z v) =
      leviCivitaConnection g (gradG g f) (i z) (mfderiv Ik I₁ i z v) :=
  h.connection (gradG b (h.pull f)) (gradG g f) (gradG b (h.pull f)).contMDiff
    (gradG g f).contMDiff (h.gradient hf) z v

theorem FixedInclusion.hol (h : FixedInclusion g A b i)
    (hf : ∀ z, (gradFun g f (i z) : E) ∈ fixedModel A (i z))
    (hj : Intertwines J i K) (hh : HolField g J (gradG g f)) :
    HolField b K (gradG b (h.pull f)) := by
  intro z v
  apply h.inj
  rw [h.hessian hf,hj,hj,h.hessian hf,hh]

end AncientKRF.Soliton
end
