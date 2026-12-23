import KRFRank.FixedGeodesy

/-! # Restricting the parallel complex structure to the fixed tangent spaces -/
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

def Intertwines (J : TangentJ I₁ M) (i : N → M) (K : TangentJ Ik N) : Prop :=
  ∀ z v, mfderiv Ik I₁ i z (K z v) = J (i z) (mfderiv Ik I₁ i z v)

omit [FiniteDimensional ℝ E] in
theorem FixedInclusion.tangent (h : FixedInclusion g A b i) (z : N) (v : TangentSpace Ik z) :
    (mfderiv Ik I₁ i z v : E) ∈ fixedModel A (i z) := by
  have he : A ∘ i = i := funext h.fixed
  have hs := mfderiv_comp_apply z (A.contMDiff.mdifferentiable (by decide) (i z))
    (h.regular.mdifferentiable (by decide) z) v
  rw [he] at hs
  exact hs.symm

omit [FiniteDimensional ℝ E] in
theorem FixedInclusion.complex (h : FixedInclusion g A b i)
    (hc : ∀ x v, mfderiv I₁ I₁ A x (J x v) = J (A x) (mfderiv I₁ I₁ A x v)) :
    ∃ K : TangentJ Ik N, Intertwines J i K := by
  have hm (z : N) (v : TangentSpace Ik z) :
      ∃ w : TangentSpace Ik z, mfderiv Ik I₁ i z w = J (i z) (mfderiv Ik I₁ i z v) := by
    let L (x : M) : E →ₗ[ℝ] E := J x
    let D : E →L[ℝ] E := mfderiv I₁ I₁ A (i z)
    let w : E := mfderiv Ik I₁ i z v
    have hw : D w = w := h.tangent z v
    apply h.full z (L (i z) w)
    change D (L (i z) w) = L (i z) w
    have hh : D (L (i z) w) = L (A (i z)) (D w) := hc (i z) w
    rw [hh,hw,h.fixed]
  choose R hR using hm
  refine ⟨fun z => ⟨⟨R z,?_⟩,?_⟩,hR⟩
  · intro u v
    apply h.inj
    rw [hR,map_add,map_add,map_add,hR,hR]
  intro c u
  change R z (c • u) = c • R z u
  apply h.inj
  rw [hR,map_smul,map_smul,map_smul,hR]

variable {K : TangentJ (𝓡 k) N}

theorem FixedInclusion.square (h : FixedInclusion g A b i) (hk : IsKahler g J)
    (hh : Intertwines J i K) (z : N) (v : TangentSpace Ik z) : K z (K z v) = -v := by
  apply h.inj
  rw [hh,hh,hk.square,map_neg]

theorem FixedInclusion.orthogonal (h : FixedInclusion g A b i) (hk : IsKahler g J)
    (hh : Intertwines J i K) (z : N) (v w : TangentSpace Ik z) :
    b.inner z (K z v) (K z w) = b.inner z v w := by
  rw [h.metric,h.metric,hh,hh,hk.orthogonal]

end AncientKRF.Soliton
end
