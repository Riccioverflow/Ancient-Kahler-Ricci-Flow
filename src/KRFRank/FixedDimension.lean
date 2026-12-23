import KRFRank.ComplexFixedFrame
import KRFRank.CriticalDimension

/-! # The Frankel bound for disjoint fixed components -/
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


variable {q : M} {d e : ℕ} {A B : M ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ M}

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem ComplexFixedFrame.subspace (hf : ComplexFixedFrame g J A p (Fin d)) :
    ∃ U : Submodule ℝ (TangentSpace I₁ p), Module.finrank ℝ U = d ∧
      ∀ v ∈ U, (mfderiv I₁ I₁ A p v : E) = (v:E) ∧
        (mfderiv I₁ I₁ A p (J p v) : E) = (J p v:E) := by
  obtain ⟨u,hu,hr⟩ := hf
  have hl : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a h₀ i
    have hh := congrArg (g.inner p (u i)) h₀
    simpa [map_sum,map_smul,smul_eq_mul,hu] using hh
  refine ⟨Submodule.span ℝ (range u),by rw [finrank_span_eq_card hl,Fintype.card_fin],?_⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem w hw => obtain ⟨i,rfl⟩ := hw; exact hr i
  | zero => simp
  | add w w' _ _ h₁ h₂ =>
    rw [map_add,map_add,map_add]
    exact ⟨congrArg₂ (fun v w : E => v + w) h₁.1 h₂.1,congrArg₂ (fun v w : E => v + w) h₁.2 h₂.2⟩
  | smul a w _ h₁ =>
    rw [map_smul,map_smul,map_smul]
    exact ⟨congrArg (fun w : E => a • w) h₁.1,congrArg (fun w : E => a • w) h₁.2⟩

theorem fixed_dimension (hk : IsKahler g J) (hb : StrictBK g J)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I₁ I₁ A x v) (mfderiv I₁ I₁ A x w) = g.inner x v w)
    (hb' : ∀ x v w, g.inner (B x) (mfderiv I₁ I₁ B x v) (mfderiv I₁ I₁ B x w) = g.inner x v w)
    (hp : A p = p) (hq : B q = q)
    (hd : ComplexFixedFrame g J A p (Fin d)) (he : ComplexFixedFrame g J B q (Fin e))
    (hdis : Disjoint (fixedComponent A p) (fixedComponent B q)) : d + e < Rk := by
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
  obtain ⟨c,L,h⟩ := closest hE hc (fixed_compact A.continuous hp) (fixed_compact B.continuous hq)
    ⟨p,fixed_mem hp⟩ ⟨q,fixed_mem hq⟩ hdis
  have hm {C : M ≃ₘ⟮I₁,I₁⟯ M} {z y : M} {k : ℕ}
      (hi : ∀ x v w, g.inner (C x) (mfderiv I₁ I₁ C x v) (mfderiv I₁ I₁ C x w) = g.inner x v w)
      (hz : C z = z) (hy : y ∈ fixedComponent C z)
      (hf : ComplexFixedFrame g J C z (Fin k)) :
      ∃ U : Submodule ℝ (TangentSpace I₁ y), Module.finrank ℝ U = k ∧
        ∀ v ∈ U, AlongSet g hE (fixedComponent C z) y v ∧
          AlongSet g hE (fixedComponent C z) y (J y v) := by
    obtain ⟨U,hu,hr⟩ := (hf.component hc hk hi hz hy).subspace
    refine ⟨U,hu,?_⟩
    have hfix (v : TangentSpace I₁ y) (hv : (mfderiv I₁ I₁ C y v : E) = (v:E)) :
        AlongSet g hE (fixedComponent C z) y v := by
      apply Eventually.of_forall
      intro r
      refine fixed_path hy (intrinsicGeodesic_contMDiff g hE y v).continuous
        (intrinsicGeodesic_zero g hE y v) ?_ r
      intro s
      rw [← intrinsicGeodesic_smul,← expMapIntrinsic_def,
        expMapIntrinsic_isometry g hE _ hi y (s • v),map_smul]
      let F (x : M) (w : E) := expMapIntrinsic g hE x w
      exact congrArg₂ F (fixed_apply hy) (congrArg (fun w : E => s • w) hv)
    intro v hv
    exact ⟨hfix v (hr v hv).1,hfix _ (hr v hv).2⟩
  obtain ⟨U,hu,hu'⟩ := hm ha hp h.left hd
  obtain ⟨W,hw,hw'⟩ := hm hb' hq h.right he
  rw [← hu,← hw]
  exact h.dimension (hn := hE) hk hb U W hu' hw'

end AncientKRF.Soliton
end
