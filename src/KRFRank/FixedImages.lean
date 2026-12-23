import KRFRank.FixedModel

/-! # Local path connectivity in the fixed component of an isometry -/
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

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [ConnectedSpace M] [NeZero Rk] in
theorem RadialChart.lift_images (he : RadialChart g y.val e) (ha : Preserves g A)
    (hi : ∃ S ∈ 𝓝 (0:E), Set.InjOn e S) :
    ∀ S ∈ 𝓝 0, he.liftFixed ha '' S ∈ 𝓝 y := by
  intro S hS
  obtain ⟨U,hU,hu⟩ := hi
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hS
  let D : E →ₗ[ℝ] E := (mfderiv I₁ I₁ A y.val).toLinearMap
  have h₁ : D ⁻¹' U ∈ 𝓝 (0:E) :=
    D.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  have h₂ := he.images _ (inter_mem (Metric.ball_mem_nhds (0:E) hδ) (inter_mem hU h₁))
  filter_upwards [(continuous_subtype_val.continuousAt (x := y)).preimage_mem_nhds h₂] with z hz
  obtain ⟨v,⟨hv,hv',hd⟩,heq⟩ := hz
  change e v = z.val at heq
  have hdv : D v = v := by
    apply hu hd hv'
    change e (mfderiv I₁ I₁ A y.val v) = e v
    rw [← he.equivariant A ha (fixed_apply y.property),heq,fixed_apply z.property]
  exact ⟨⟨v,hdv⟩,hball hv,Subtype.ext heq⟩

theorem locally_path_fixed (hc : RiemannianMetricComplete g) (ha : Preserves g A) (p : M) :
    LocallyPathConnectedSpace (fixedComponent A p) := by
  constructor
  intro y
  rw [hasBasis_self]
  intro S hS
  obtain ⟨e,he,hi⟩ := radial_injective hc y.val
  have hh := (he.lift_cont (y := y) ha).self_of_nhds
  have hs : he.liftFixed ha ⁻¹' S ∈ 𝓝 (0 : fixedModel A y.val) :=
    hh.preimage_mem_nhds (by rwa [he.lift_center])
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (he.lift_cont (y := y) ha))
  refine ⟨_,he.lift_images (y := y) ha hi _ (Metric.ball_mem_nhds _ hδ),?_,?_⟩
  · exact ((convex_ball (0 : fixedModel A y.val) δ).isPathConnected
      ⟨0,Metric.mem_ball_self hδ⟩).image' (fun _ hv => (hball hv).2.continuousWithinAt)
  rintro _ ⟨v,hv,rfl⟩
  exact (hball hv).1


end AncientKRF.Soliton
end
