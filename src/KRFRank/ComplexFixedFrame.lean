import KRFRank.TopTraceGap

/-! # Frames fixed together with their complex rotations -/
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

variable {ι : Type*} [DecidableEq ι]

def ComplexFixedFrame (g : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M)
    (A : M ≃ₘ⟮I₁,I₁⟯ M) (p : M) (ι : Type*) [DecidableEq ι] : Prop :=
  ∃ e : ι → TangentSpace I₁ p, (∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0) ∧
    ∀ i, (mfderiv I₁ I₁ A p (e i) : E) = (e i : E) ∧
      (mfderiv I₁ I₁ A p (J p (e i)) : E) = (J p (e i) : E)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] [CompactSpace M] in
theorem ComplexFixedFrame.along {γ : ℝ → M} {A : M ≃ₘ⟮I₁,I₁⟯ M}
    (hk : IsKahler g J)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w)
    (hc : ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ γ) (hh : ∀ s, A (γ s) = γ s)
    (h : ComplexFixedFrame g J A (γ 0) ι) : ComplexFixedFrame g J A (γ 1) ι := by
  obtain ⟨e,he,hr⟩ := h
  choose U hu hp hj using fun i => segment_line hk hc zero_lt_one (e i)
  refine ⟨fun i => U i 1,fun i j => ?_,fun i => ?_⟩
  · rw [(hp i).inner (hp j) hc (right_mem_Icc.mpr zero_le_one),hu,hu,he]
  constructor
  · have h₀ := (hp i).turn (hp i) (c := 1) (s := 0) hc ha hh
      (by rw [hu,one_smul,zero_smul,add_zero]; exact (hr i).1) (right_mem_Icc.mpr zero_le_one)
    simpa only [one_smul,zero_smul,add_zero] using h₀
  have h₁ := (hj i).turn (hj i) (c := 1) (s := 0) hc ha hh
    (by rw [hu,one_smul,zero_smul,add_zero]; exact (hr i).2) (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul,zero_smul,add_zero] using h₁

theorem ComplexFixedFrame.component {x : M} {A : M ≃ₘ⟮I₁,I₁⟯ M}
    (hP : ComplexFixedFrame g J A p ι) (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w)
    (hp : A p = p) (hx : x ∈ fixedComponent A p) : ComplexFixedFrame g J A x ι := by
  refine propagate_prop (P := fun z => ComplexFixedFrame g J A z ι)
    isPreconnected_connectedComponentIn ?_ (fixed_mem hp) hx hP
  intro z hz
  filter_upwards [nearby_fixed hc A ha (fixed_apply hz)] with w hw
  intro hw'
  obtain ⟨γ,hγ,h₀,h₁,he⟩ := hw (fixed_apply hw')
  constructor
  · rw [← h₀,← h₁]
    exact ComplexFixedFrame.along hk ha hγ he
  have hr : ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ (fun t : ℝ => γ (1-t)) :=
    hγ.comp ((contDiff_const.sub contDiff_id).contMDiff)
  intro h
  have hw₀ : ComplexFixedFrame g J A (γ (1-0)) ι := by simpa only [sub_zero,h₁] using h
  simpa only [sub_self,h₀] using ComplexFixedFrame.along hk ha hr (fun t => he _) hw₀

end AncientKRF.Soliton
end
