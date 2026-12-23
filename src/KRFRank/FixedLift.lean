import KRFRank.FixedAxis
import KRFCover.Rotate

/-! # Smooth tangent fields detected under the fixed immersion -/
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


omit [FiniteDimensional ℝ E] in
theorem FixedInclusion.detect_smooth (h : FixedInclusion g A b i)
    (V : ∀ z : N, TangentSpace Ik z) (z : N)
    (hv : ContMDiffAt Ik (I₁).tangent ∞ (tangentMap Ik I₁ i ∘ (T% V)) z) :
    ContMDiffAt Ik (Ik).tangent ∞ (T% V) z := by
  obtain ⟨R,hR,he⟩ := h.retract z
  have hd : ∀ᶠ y in 𝓝 z, ContMDiffAt I₁ Ik 1 R (i y) :=
    (h.regular z).continuousAt.eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hR.of_le (by simp)))
  have hs : ContMDiffAt (I₁).tangent (Ik).tangent ∞ (tangentMap I₁ Ik R)
      ((tangentMap Ik I₁ i ∘ (T% V)) z) :=
    ContMDiffAt.contMDiffAt_tangentMap (X := (tangentMap Ik I₁ i ∘ (T% V)) z) hR (by simp)
  apply (hs.comp z hv).congr_of_eventuallyEq
  filter_upwards [hd,he.eventuallyEq_nhds] with y hy hey
  change (⟨y,V y⟩ : TangentBundle Ik N) =
    tangentMap I₁ Ik R (tangentMap Ik I₁ i ⟨y,V y⟩)
  rw [← tangentMap_comp_at _ (hy.mdifferentiableAt (by decide))
    (h.regular.mdifferentiable (by decide) y)]
  have hm := hey.mfderiv_eq (I := Ik) (I' := Ik)
  rw [mfderiv_id] at hm
  have hg : (R ∘ i) y = y := hey.eq_of_nhds
  change _ = (⟨(R ∘ i) y, mfderiv Ik Ik (R ∘ i) y (V y)⟩ : TangentBundle Ik N)
  rw [hm]
  exact congrArg (fun w : N => (⟨w,V y⟩ : TangentBundle Ik N)) hg.symm

end AncientKRF.Soliton
end
