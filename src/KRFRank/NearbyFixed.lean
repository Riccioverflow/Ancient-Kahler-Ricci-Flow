import KRFRank.LinearChart

/-! # Local connection of fixed points by smooth curves fixed pointwise -/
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

theorem nearby_fixed (hc : RiemannianMetricComplete g) (A : M ≃ₘ⟮I₁,I₁⟯ M)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w)
    (hp : A p = p) :
    ∀ᶠ y in 𝓝 p, A y = y → ∃ γ : ℝ → M,
      ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ γ ∧ γ 0 = p ∧ γ 1 = y ∧ ∀ t, A (γ t) = γ t := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : IsManifold 𝓘(ℝ,E) 1 M := IsManifold.of_le (I := 𝓘(ℝ,E)) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ,E) M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle 𝓘(ℝ,E) M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,E) M
  let m : MetricSpace M := HopfRinow.riemMetricSpace (I := 𝓘(ℝ,E)) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold 𝓘(ℝ,E) M := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace M m.toUniformSpace := hc.complete
  have hE : IsMetricNorm (I := 𝓘(ℝ,E)) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  obtain ⟨ρ,hr,hρ⟩ := normals hE
  obtain ⟨e,he⟩ := hρ p
  let L : E →L[ℝ] E := mfderiv I₁ I₁ A p
  let B (x : M) (z : E) := expMapIntrinsic g hE x z
  have hcov (v : E) : A (B p v) = B p (L v) := by
    refine (expMapIntrinsic_isometry g hE A ha p v).trans ?_
    exact congrArg (fun x => B x (L v)) hp
  have ht : p ∈ e.target := by rw [← he.center]; exact e.map_source he.origin
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  obtain ⟨v,hv,rfl⟩ : ∃ v ∈ e.source, e v = y := ⟨_,e.map_target hy,e.right_inv hy⟩
  intro hy'
  have hm : L v ∈ e.source := by
    let G (x : M) (w : E) := g.inner x w w
    have he' : G (A p) (L v) = G p v := ha p v v
    rw [hp] at he'
    rw [he.source] at hv ⊢
    exact he'.trans_lt hv
  have hx : L v = v := by
    have hh : e (L v) = e v := by
      rw [he.exp _ hm]
      exact (hcov v).symm.trans ((congrArg A (he.exp _ hv).symm).trans hy')
    exact (e.left_inv hm).symm.trans ((congrArg e.symm hh).trans (e.left_inv hv))
  refine ⟨intrinsicGeodesic g hE p v,intrinsicGeodesic_contMDiff g hE p v,
    intrinsicGeodesic_zero g hE p v,(he.exp _ hv).symm,fun t => ?_⟩
  rw [← intrinsicGeodesic_smul g hE p v t]
  exact (hcov (t • v)).trans (congrArg (B p) (by rw [map_smul,hx]))

end AncientKRF.Soliton
end
