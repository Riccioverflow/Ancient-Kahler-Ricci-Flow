import KRFRank.CriticalPath
import KRFRank.NormalCharts
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
import DifferentialGeometry.Geometry.Metric.Completeness

/-! # Linear form of the Hamiltonian action near a critical point -/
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

def spin (hk : IsKahler g J) (f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯) (p : M) (t : ℝ) (v : E) : E :=
  (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (action hk f t) p v : E)

structure LinearChart (hk : IsKahler g J) (f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯) (p : M)
    (e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞) : Prop where
  origin : (0:E) ∈ e.source
  center : e 0 = p
  deriv : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e 0 = ContinuousLinearMap.id ℝ E
  maps : ∀ t v, v ∈ e.source → spin hk f p t v ∈ e.source
  equivariant : ∀ t v, v ∈ e.source → action hk f t (e v) = e (spin hk f p t v)
  value : ∀ v ∈ e.source, (∀ t, spin hk f p t v = v) → f (e v) = f p

theorem linear_chart (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0) :
    ∃ e, LinearChart hk f p e := by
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
  have hm (t : ℝ) (v : E) (hv : v ∈ e.source) : spin hk f p t v ∈ e.source := by
    have h := action_isometry hk hs t p v v
    let G (x : M) (w : E) := g.inner x w w
    have he' : G (action hk f t p) (spin hk f p t v) = G p v := h
    rw [action_fixed hk hp t] at he'
    rw [he.source] at hv ⊢
    exact he'.trans_lt hv
  let A (x : M) (z : E) := expMapIntrinsic g hE x z
  have hcov (t : ℝ) (v : E) :
      action hk f t (expMapIntrinsic g hE p v) = A p (spin hk f p t v) := by
    refine (expMapIntrinsic_isometry g hE (action hk f t) (action_isometry hk hs t) p v).trans ?_
    exact congrArg (fun x => A x (spin hk f p t v)) (action_fixed hk hp t)
  refine ⟨e,he.origin,he.center,he.deriv,hm,?_,?_⟩
  · intro t v hv
    rw [he.exp _ hv,he.exp _ (hm _ _ hv)]
    exact hcov t v
  intro v hv hfix
  have hz (r : ℝ) : gradFun g f (intrinsicGeodesic g hE p v r) = 0 := by
    refine (critical_iff_fixed hk).mpr (fun t => ?_)
    rw [← intrinsicGeodesic_smul g hE p v r]
    have ht : spin hk f p t (r • v) = r • v := by
      unfold spin
      rw [map_smul]
      exact congrArg (fun z : E => r • z) (hfix t)
    exact (hcov t (r • v)).trans (congrArg (fun z : E => expMapIntrinsic g hE p z) ht)
  have hx := critical_path (intrinsicGeodesic_contMDiff g hE p v) hz 1 0
  rw [intrinsicGeodesic_zero] at hx
  rw [he.exp _ hv]
  exact hx

end AncientKRF.Soliton
end
