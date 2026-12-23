import KRFRank.LinearChart
import KRFRank.RadialEquation
import KRFRank.LineDerivatives

/-! # Exponential coordinates for testing local extrema and descending directions -/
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
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {e : E → M}

structure RadialChart (g : SmoothRiemannianMetric I₁ M) (p : M) (e : E → M) : Prop where
  center : e 0 = p
  smooth : ∀ᶠ u in 𝓝 (0:E), ContMDiffAt I₁ I₁ ∞ e u
  images : ∀ S ∈ 𝓝 (0:E), e '' S ∈ 𝓝 p
  geodesic : ∀ v, ContMDiff Iᵣ I₁ ∞ (fun t : ℝ => e (t • v)) ∧
    IsGeodesic g (fun t : ℝ => e (t • v)) ∧
    (velocity (I := I₁) (fun t : ℝ => e (t • v)) 0 : E) = v
  equivariant : ∀ (A : M ≃ₘ⟮I₁,I₁⟯ M),
    (∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w) →
    A p = p → ∀ v : E, A (e v) = e (mfderiv I₁ I₁ A p v)

theorem radial_chart (hc : RiemannianMetricComplete g) (p : M) :
    ∃ e, RadialChart g p e := by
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
  let A (x : M) (z : E) := expMapIntrinsic g hE x z
  have heq : A p =ᶠ[𝓝 (0:E)] (e : E → M) :=
    by filter_upwards [e.open_source.mem_nhds he.origin] with z hz; exact (he.exp z hz).symm
  refine ⟨A p,heq.self_of_nhds.trans he.center,?_,?_,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds he.origin,eventually_eventually_nhds.mpr heq] with z hz he'
    exact (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hz)).congr_of_eventuallyEq he'
  · intro S hS
    have hp : p ∈ e.target := he.center ▸ e.map_source he.origin
    have ht := (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds hp)).continuousAt.tendsto
    have hh : e.symm p = 0 := (congrArg e.symm he.center.symm).trans (e.left_inv he.origin)
    change Tendsto (e.symm : M → E) (𝓝 p) (𝓝 (e.symm p)) at ht
    rw [hh] at ht
    filter_upwards [ht hS,e.open_target.mem_nhds hp] with y hy hy'
    exact ⟨e.symm y,hy,(he.exp _ (e.map_target hy')).symm.trans (e.right_inv hy')⟩
  · intro v
    have h : (fun t : ℝ => A p (t • v)) = intrinsicGeodesic g hE p v :=
      funext (fun t => intrinsicGeodesic_smul g hE p v t)
    rw [h]
    exact ⟨intrinsicGeodesic_contMDiff g hE p v,intrinsicGeodesic_isGeodesic g hE p v,
      intrinsicGeodesic_mfderiv_zero g hE p v⟩
  intro B hB hp v
  exact (expMapIntrinsic_isometry g hE B hB p v).trans
    (congrArg (fun x => A x (mfderiv I₁ I₁ B p v)) hp)

end AncientKRF.Soliton
end
