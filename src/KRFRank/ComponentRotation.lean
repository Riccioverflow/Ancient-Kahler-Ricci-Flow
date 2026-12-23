import KRFRank.FixedGeodesic
import KRFRank.FixedRotation
import KRFRank.NearbyFixed

/-! # A rotation occurring at one point persists throughout a fixed component -/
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
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)

theorem propagate_prop {X : Type*} [TopologicalSpace X] {s : Set X} {P : X → Prop}
    (hc : IsPreconnected s)
    (h : ∀ x ∈ s, ∀ᶠ y in 𝓝 x, y ∈ s → (P x ↔ P y))
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) (hp : P x) : P y := by
  let U := interior {z | z ∈ s → P z}
  let V := interior {z | z ∈ s → ¬ P z}
  have hu {z} (hz : z ∈ s) (he : P z) : z ∈ U := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h z hz] with w hw
    exact fun hw' => (hw hw').mp he
  have hv {z} (hz : z ∈ s) (he : ¬ P z) : z ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h z hz] with w hw
    exact fun hw' h' => he ((hw hw').mpr h')
  have hs : s ⊆ U ∪ V := fun _ hz => (em _).imp (hu hz) (hv hz)
  by_contra hn
  obtain ⟨z,hz,h₁,h₂⟩ := hc U V isOpen_interior isOpen_interior hs
    ⟨x,hx,hu hx hp⟩ ⟨y,hy,hv hy hn⟩
  exact (show z ∈ s → ¬ P z from interior_subset h₂) hz
    ((show z ∈ s → P z from interior_subset h₁) hz)

theorem Rotates.component {a b : ℝ} {x : M} {A : M ≃ₘ⟮I₁,I₁⟯ M}
    (hP : Rotates g J A p a b) (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w)
    (hp : A p = p) (hx : x ∈ fixedComponent A p) : Rotates g J A x a b := by
  refine propagate_prop (P := fun z => Rotates g J A z a b)
    isPreconnected_connectedComponentIn ?_ (fixed_mem hp) hx hP
  intro z hz
  filter_upwards [nearby_fixed hc A ha (fixed_apply hz)] with w hw
  intro hw'
  obtain ⟨γ,hγ,h₀,h₁,he⟩ := hw (fixed_apply hw')
  constructor
  · rw [← h₀,← h₁]
    exact Rotates.along hk ha hγ he
  have hr : ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ (fun t : ℝ => γ (1-t)) :=
    hγ.comp ((contDiff_const.sub contDiff_id).contMDiff)
  intro h
  have hw₀ : Rotates g J A (γ (1-0)) a b := by simpa only [sub_zero,h₁] using h
  simpa only [sub_self,h₀] using Rotates.along hk ha hr (fun t => he _) hw₀

end AncientKRF.Soliton
end
