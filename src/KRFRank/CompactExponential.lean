import KRFRank.SphereExponential
import KRFRank.ReflectionFamily

/-! # Smooth radial maps in the compact case -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "I₀" => ModelWithCorners.prod I₁ I₁
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open TwoPlanes Soliton

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem completeExp_compact [NeZero n] [ConnectedSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I₁ M) :
    ∃ P : M → En → M, CompleteExp g P := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace En M
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle En (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let m : MetricSpace M := HopfRinow.riemMetricSpace (I := I₁) (M := M)
  let : MetricSpace M := m
  let : PseudoMetricSpace M := m.toPseudoMetricSpace
  let : PseudoEMetricSpace M := m.toPseudoEMetricSpace
  let : UniformSpace M := m.toUniformSpace
  let : IsRiemannianManifold I₁ M := ⟨fun _ _ => rfl⟩
  let : @CompleteSpace M m.toUniformSpace := by infer_instance
  have hE : IsMetricNorm (I := I₁) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  let P := fun (p : M) (v : En) => expMapIntrinsic g hE p v
  have he (p : M) (v : En) : (fun t : ℝ => P p (t • v)) = intrinsicGeodesic g hE p v :=
    funext (intrinsicGeodesic_smul g hE p v)
  refine ⟨P,Intrinsic.intrinsicFiber_smooth g hE,?_,
    Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero g hE,?_,?_⟩
  · intro p
    have h := congrFun (he p 0) 0
    simpa only [zero_smul] using h.trans (intrinsicGeodesic_zero g hE p 0)
  · intro p v
    rw [he]
    exact intrinsicGeodesic_isGeodesic g hE p v
  intro p v
  rw [he]
  exact intrinsicGeodesic_mfderiv_zero g hE p v


end AncientKRF.Sphere.Dolbeault
end
