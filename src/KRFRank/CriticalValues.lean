import KRFRank.LinearChart

/-! # Local constancy of the potential on the critical set and finiteness of critical values -/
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

variable {hk : IsKahler g J} {e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem LinearChart.fixed_iff (he : LinearChart hk f p e)
    {v : E} (hv : v ∈ e.source) :
    gradFun g f (e v) = 0 ↔ ∀ t, spin hk f p t v = v := by
  rw [critical_iff_fixed hk]
  refine ⟨fun h t => ?_,fun h t => (he.equivariant t v hv).trans (congrArg e (h t))⟩
  have hx := (he.equivariant t v hv).symm.trans (h t)
  exact (e.left_inv (he.maps t v hv)).symm.trans
    ((congrArg e.symm hx).trans (e.left_inv hv))

theorem critical_neighborhood (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0) :
    ∀ᶠ x in 𝓝 p, gradFun g f x = 0 → f x = f p := by
  obtain ⟨e,he⟩ := linear_chart hc hk hs hp
  have hp' : p ∈ e.target := by rw [← he.center]; exact e.map_source he.origin
  filter_upwards [e.open_target.mem_nhds hp'] with x hx
  obtain ⟨v,hv,rfl⟩ : ∃ v ∈ e.source, e v = x := ⟨_,e.map_target hx,e.right_inv hx⟩
  exact fun h => he.value v hv ((he.fixed_iff hv).mp h)

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem critical_compact (hk : IsKahler g J) (f : C^∞⟮I₁,M;ℝ⟯) :
    IsCompact {x | gradFun g f x = 0} := by
  have he : {x | gradFun g f x = 0} = ⋂ t, {x | action hk f t x = x} := by
    ext x
    simp only [mem_ofPred_eq,critical_iff_fixed hk,mem_iInter]
  rw [he]
  exact (isClosed_iInter (fun t => isClosed_eq (action hk f t).continuous continuous_id)).isCompact

theorem finite_image_of_local {X Y : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) {u : X → Y} (h : ∀ p ∈ s, ∀ᶠ x in 𝓝 p, x ∈ s → u x = u p) :
    (u '' s).Finite := by
  let U (p : X) := interior {x | x ∈ s → u x = u p}
  have hp : s ⊆ ⋃ p ∈ s, U p :=
    fun p hp => mem_iUnion₂.mpr ⟨p,hp,mem_interior_iff_mem_nhds.mpr (h p hp)⟩
  obtain ⟨d,_,hd,hc⟩ := hs.elim_finite_subcover_image (c := U) (fun _ _ => isOpen_interior) hp
  refine (hd.image u).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨p,hp,(interior_subset hxp hx).symm⟩

theorem critical_values_finite (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) :
    ((f : M → ℝ) '' {x | gradFun g f x = 0}).Finite :=
  finite_image_of_local (critical_compact hk f) fun _ hp => critical_neighborhood hc hk hs hp

end AncientKRF.Soliton
end
