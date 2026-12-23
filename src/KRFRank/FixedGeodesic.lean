import KRFRank.LinearChart

/-! # Geodesics inside a connected component of the fixed set of an isometry -/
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
open DifferentialGeometry.Geometry.Geodesic.Equation

section Topological
variable {X : Type*} [TopologicalSpace X] {A : X → X} {u x : X}

def fixedComponent (A : X → X) (u : X) : Set X := connectedComponentIn {x | A x = x} u

theorem fixed_mem (hu : A u = u) : u ∈ fixedComponent A u :=
  mem_connectedComponentIn hu

theorem fixed_apply (hx : x ∈ fixedComponent A u) : A x = x :=
  connectedComponentIn_subset _ _ hx

theorem fixed_compact [CompactSpace X] [T2Space X] (ha : Continuous A) (hu : A u = u) :
    IsCompact (fixedComponent A u) := by
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  have he : IsClosed {x | A x = x} := isClosed_eq ha continuous_id
  exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
    (subset_closure (fixed_mem hu)) (closure_minimal (connectedComponentIn_subset _ _) he)

theorem fixed_path (hx : x ∈ fixedComponent A u) {γ : ℝ → X}
    (hc : Continuous γ) (h₀ : γ 0 = x) (h : ∀ t, A (γ t) = γ t) (t : ℝ) :
    γ t ∈ fixedComponent A u := by
  have hh : range γ ⊆ fixedComponent A x :=
    (isPreconnected_range hc).subset_connectedComponentIn ⟨0,h₀⟩ (by rintro _ ⟨s,rfl⟩; exact h s)
  unfold fixedComponent at hx ⊢
  rw [connectedComponentIn_eq hx]
  exact hh (mem_range_self _)

end Topological

/- The argument of Orbit.axis with just one fixed-time isometry. -/
omit [ConnectedSpace M] [CompleteSpace E] in
theorem fixed_geodesic (hg : RiemannianMetricComplete g) (A : M ≃ₘ⟮I₁,I₁⟯ M)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w)
    (hp : A p = p) (v : TangentSpace I₁ p) (hr : (mfderiv I₁ I₁ A p v : E) = (v:E)) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ γ ∧ IsGeodesic g γ ∧
      γ 0 = p ∧ (mfderiv 𝓘(ℝ,ℝ) I₁ γ 0 1 : E) = (v:E) ∧
      ∀ t, A (γ t) = γ t := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hg.complete
  let hE : IsMetricNorm (I := I₁) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  refine ⟨intrinsicGeodesic g hE p v,intrinsicGeodesic_contMDiff g hE p v,
    intrinsicGeodesic_isGeodesic g hE p v, intrinsicGeodesic_zero g hE p v,
    intrinsicGeodesic_mfderiv_zero g hE p v,fun t => ?_⟩
  let w : E := t • v
  have e : (mfderiv I₁ I₁ A p (t • v) : E) = w := by
    rw [map_smul]
    exact congrArg (fun y : E => t • y) hr
  have eq := expMapIntrinsic_isometry g hE A ha p (t • v)
  rw [← intrinsicGeodesic_smul g hE p v t]
  refine eq.trans ?_
  let B (x : M) (z : E) := expMapIntrinsic g hE x z
  exact congrArg₂ B hp e

end AncientKRF.Soliton
end
