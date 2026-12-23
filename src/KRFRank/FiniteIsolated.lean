import KRFRank.IsolatedCritical

/-! # Finiteness of the isolated critical points, allowing other components -/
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

def isolated (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (f : M → ℝ) (x : M) : Prop :=
  gradFun g f x = 0 ∧ ∀ᶠ y in 𝓝 x, gradFun g f y = 0 → y = x

variable {hk : IsKahler g J} {e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem LinearChart.isolated_center (he : LinearChart hk f p e)
    {x : M} (hx : x ∈ e.target) (hi : isolated g f x) : x = p := by
  obtain ⟨v,hv,rfl⟩ : ∃ v ∈ e.source, e v = x := ⟨_,e.map_target hx,e.right_inv hx⟩
  have hf := (he.fixed_iff hv).mp hi.1
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] (1:ℝ)) (𝓝 v) := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    simpa only [one_smul] using (hc.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
  have h₀ := e.open_source.mem_nhds hv
  have hl := (e.contMDiffOn_toFun.contMDiffAt h₀).continuousAt.tendsto
  obtain ⟨r,hr,hrs,hr'⟩ :=
    ((show ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r from self_mem_nhdsWithin).and
      (ht.eventually ((show ∀ᶠ z in 𝓝 v, z ∈ e.source from h₀).and
        (hl.eventually hi.2)))).exists
  have hh : gradFun g f (e (r • v)) = 0 := by
    apply (he.fixed_iff hrs).mpr
    intro t
    unfold spin
    rw [map_smul]
    exact congrArg (fun z : E => r • z) (hf t)
  have hq : r • v = v :=
    (e.left_inv hrs).symm.trans ((congrArg e.symm (hr' hh)).trans (e.left_inv hv))
  have hz : (r - 1) • v = 0 := by rw [sub_smul,one_smul,hq,sub_self]
  rw [(smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hr.ne'),he.center]

theorem isolated_finite (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) :
    {x | isolated g f x}.Finite := by
  let s := {x | gradFun g f x = 0}
  let U (p : M) := interior {x | isolated g f x → x = p}
  have hp : s ⊆ ⋃ p ∈ s, U p := by
    intro p hp
    obtain ⟨e,he⟩ := linear_chart hc hk hs (p := p) hp
    refine mem_iUnion₂.mpr ⟨p,hp,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hx : p ∈ e.target := by rw [← he.center]; exact e.map_source he.origin
    exact mem_of_superset (e.open_target.mem_nhds hx) fun _ h => he.isolated_center h
  obtain ⟨d,_,hd,hsub⟩ := (critical_compact hk f).elim_finite_subcover_image
    (c := U) (fun _ _ => isOpen_interior) hp
  refine hd.subset ?_
  intro x hx
  obtain ⟨p,hp,hxp⟩ := mem_iUnion₂.mp (hsub (show x ∈ s from hx.1))
  have he : x = p := interior_subset hxp hx
  exact he.symm ▸ hp

end AncientKRF.Soliton
end
