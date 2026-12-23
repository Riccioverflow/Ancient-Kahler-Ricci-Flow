import KRFRank.FixedAtlas
import KRFRank.LeafRetraction
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion

/-! # The induced metric and all fixed tangent vectors on the smooth fixed component -/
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




open Rectangles
variable {y : fixedComponent A p} {k : ℕ}
local notation "Vk" => EuclideanSpace ℝ (Fin k)
local notation "Ik" => 𝓘(ℝ,Vk)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  [IsManifold (𝓡 k) ∞ N]

structure FixedInclusion (g : SmoothRiemannianMetric I₁ M) (A : M ≃ₘ⟮I₁,I₁⟯ M)
    (b : SmoothRiemannianMetric Ik N) (i : N → M) : Prop where
  isometry : Preserves g A
  regular : ContMDiff Ik I₁ ∞ i
  inj : ∀ z, Function.Injective (mfderiv Ik I₁ i z)
  metric : ∀ z u v, b.inner z u v = g.inner (i z) (mfderiv Ik I₁ i z u) (mfderiv Ik I₁ i z v)
  fixed : ∀ z, A (i z) = i z
  full : ∀ z (w : E), w ∈ fixedModel A (i z) → ∃ v : Vk, (mfderiv Ik I₁ i z v : E) = w
  retract : ∀ z, ∃ R : M → N, ContMDiffAt I₁ Ik ∞ R (i z) ∧ R ∘ i =ᶠ[𝓝 z] id

omit [ConnectedSpace M] [CompactSpace M] [CompleteSpace E] [NeZero Rk] [T2Space M]
  [IsManifold Ik ∞ N] [IsManifold I₁ ∞ M] in
theorem fixed_full {i : N → M} (hi : ContMDiff Ik I₁ ∞ i) (h : ∀ z, A (i z) = i z)
    (z : N) (hj : Function.Injective (mfderiv Ik I₁ i z))
    (hd : Module.finrank ℝ (fixedModel A (i z)) = k) (w : E) (hw : w ∈ fixedModel A (i z)) :
    ∃ v : Vk, (mfderiv Ik I₁ i z v : E) = w := by
  let L : Vk →ₗ[ℝ] E := (mfderiv Ik I₁ i z).toLinearMap
  have he : A ∘ i = i := funext h
  have hh : LinearMap.range L ≤ fixedModel A (i z) := by
    rintro _ ⟨v,rfl⟩
    have hs := mfderiv_comp_apply z (A.contMDiff.mdifferentiable (by decide) (i z))
      (hi.mdifferentiable (by decide) z) v
    rw [he] at hs
    exact hs.symm
  have heq : LinearMap.range L = fixedModel A (i z) := by
    apply Submodule.eq_of_le_of_finrank_eq hh
    rw [hd,LinearMap.finrank_range_of_inj (show Function.Injective L from hj),finrank_euclideanSpace_fin]
  exact (show w ∈ LinearMap.range L from heq.symm ▸ hw)

theorem induced_fixed_metric (hc : RiemannianMetricComplete g) (ha : Preserves g A)
    (hd : ∀ z : fixedComponent A p, Module.finrank ℝ (fixedModel A z.val) = k) :
    ∃ _ : ChartedSpace Vk (fixedComponent A p), ∃ _ : IsManifold Ik ∞ (fixedComponent A p),
      ∃ b : SmoothRiemannianMetric Ik (fixedComponent A p),
        FixedInclusion g A b (Subtype.val : fixedComponent A p → M) := by
  let i : fixedComponent A p → M := Subtype.val
  let a := fun z : fixedComponent A p => Classical.choice (fixed_leaf_chart hc ha (hd z))
  let := LeafChart.atlasOf a
  let hM : IsManifold Ik ∞ (fixedComponent A p) := LeafChart.manifold a
  have hi : ContMDiff Ik I₁ ∞ i := LeafChart.inclusion a
  have hj := LeafChart.injective a
  have hf : ∀ z, A (i z) = i z := fun z => fixed_apply z.property
  exact ⟨LeafChart.atlasOf a,hM,g.pullback i hi hj,ha,hi,hj,fun _ _ _ => rfl,hf,
    fun z => fixed_full hi hf z (hj z) (hd z),LeafChart.retract a⟩

end AncientKRF.Soliton
end
