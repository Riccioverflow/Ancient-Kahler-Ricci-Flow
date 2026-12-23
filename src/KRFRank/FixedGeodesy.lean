import KRFRank.FixedInclusion
import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.Composition

/-! # The second fundamental form vanishes on a fixed component -/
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

theorem Preserves.totally_geodesic (ha : Preserves g A) :
    hasVanishingSecondFundamentalFormAlongCurves g g A := by
  intro γ t hγ
  let B := secondFundamentalFormDiagonalAlongCurve g g A γ t
  obtain ⟨w,hw⟩ := (A.mfderivToContinuousLinearEquiv (by decide) (γ t)).surjective B
  change mfderiv I₁ I₁ A (γ t) w = B at hw
  have hd := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
    A.contMDiff (gN := g) (gM := g) ha
    (γ t) (mfderiv Iᵣ I₁ γ t 1) (mfderiv Iᵣ I₁ γ t 1) w
  rw [secondFundamentalFormAmbientAt_diagonal_along_curve g g A.contMDiff γ hγ t,hw] at hd
  by_contra hn
  exact (g.pos _ B hn).ne' hd

theorem FixedInclusion.totally_geodesic (h : FixedInclusion g A b i) :
    hasVanishingSecondFundamentalFormAlongCurves b g i := by
  intro γ t hγ
  let B := secondFundamentalFormDiagonalAlongCurve b g i γ t
  have he : A ∘ i = i := funext h.fixed
  have hf : (B:E) ∈ fixedModel A (i (γ t)) := by
    have hh := secondFundamentalFormDiagonalAlongCurve_comp b g g h.regular A.contMDiff γ t
    rw [he,h.isometry.totally_geodesic (fun s => i (γ s)) t (h.regular.comp hγ),zero_add] at hh
    exact hh.symm
  obtain ⟨w,hw⟩ := h.full _ _ hf
  have hd := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
    h.regular (gN := b) (gM := g) (fun z u v => (h.metric z u v).symm)
    (γ t) (mfderiv Iᵣ Ik γ t 1) (mfderiv Iᵣ Ik γ t 1) w
  rw [secondFundamentalFormAmbientAt_diagonal_along_curve b g h.regular γ hγ t,hw] at hd
  by_contra hn
  exact (g.pos _ B hn).ne' hd

end AncientKRF.Soliton
end
