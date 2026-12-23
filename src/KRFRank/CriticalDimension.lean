import KRFRank.ClosestExistence
import KRFRank.WeightSpace

/-! # Dimension sum of the kernels at different critical levels -/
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
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}

open Frankel
variable [SigmaCompactSpace M]

theorem criticalLevel_dimension (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) {b : ℝ} (hne : a ≠ b)
    (ha : (criticalLevel g f a).Nonempty) (hd : (criticalLevel g f b).Nonempty) :
    ∃ x ∈ criticalLevel g f a, ∃ y ∈ criticalLevel g f b,
      Module.finrank ℝ (weightSpace g x 0) + Module.finrank ℝ (weightSpace g y 0) < Rk := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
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
  have hdis : Disjoint (criticalLevel g f a) (criticalLevel g f b) :=
    Set.disjoint_left.mpr fun _ hx hy => hne (hx.2.symm.trans hy.2)
  obtain ⟨c,L,h⟩ := closest hE hc (criticalLevel_compact hk f a) (criticalLevel_compact hk f b)
    ha hd hdis
  have hm (u : ℝ) (z : M) (hz : z ∈ criticalLevel g f u)
      (v : TangentSpace I₁ z) (hv : Weight g z v 0) :
      AlongSet g hE (criticalLevel g f u) z v := by
    let γ := intrinsicGeodesic g hE z v
    have hz' (s : ℝ) : gradFun g f (γ s) = 0 := by
      apply (critical_iff_fixed hk).mpr
      intro t
      unfold γ
      rw [← intrinsicGeodesic_smul,← expMapIntrinsic_def,
        expMapIntrinsic_isometry g hE _ (action_isometry hk hs _) z (s • v),map_smul]
      have he : (mfderiv I₁ I₁ (action hk f t) z v : E) = v := by
        rw [hv.linearization hk hs hz.1,zero_mul,Real.cos_zero,Real.sin_zero,one_smul,
          zero_smul,add_zero]
      change expMapIntrinsic g hE (action hk f t z)
        (s • (mfderiv I₁ I₁ (action hk f t) z v : E)) = expMapIntrinsic g hE z (s • (v : E))
      rw [he,action_fixed hk hz.1]
    apply Eventually.of_forall
    intro s
    refine ⟨hz' s,?_⟩
    have hval := critical_path (intrinsicGeodesic_contMDiff g hE z v) hz' s 0
    rw [intrinsicGeodesic_zero] at hval
    exact hval.trans hz.2
  refine ⟨c 0,h.left,c L,h.right,h.dimension (hn := hE) hk hb _ _ ?_ ?_⟩
  · intro v hv
    have hw := weight_mem.mp hv
    exact ⟨hm a _ h.left v hw,hm a _ h.left _ (hw.rotate hk)⟩
  intro v hv
  have hw := weight_mem.mp hv
  exact ⟨hm b _ h.right v hw,hm b _ h.right _ (hw.rotate hk)⟩

end AncientKRF.Soliton
end
