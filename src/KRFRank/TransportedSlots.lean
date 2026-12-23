import KRFRank.MaximumTransport
import KRFRank.OrderParallel

/-! # Families of tensor arguments transported along every smooth curve -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace


variable {k : ℕ}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

def TransportedSlots (g : SmoothRiemannianMetric I M)
    (P : ∀ x : M, (Fin k → TangentSpace I x) → Prop) (A : TF k) : Prop :=
  ∀ γ : ℝ → M, ContMDiff Iᵣ I ∞ γ → ∀ z, P (γ 0) z →
    ∃ V : Fin k → ∀ t, TangentSpace I (γ t),
      (fun i => V i 0) = z ∧ (∀ i, ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ (V i) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, P (γ t) (fun i => V i t) ∧ A (γ t) (fun i => V i t) = A (γ 0) z

def freeSlot (P : ∀ x : M, (Fin k → TangentSpace I x) → Prop)
    (x : M) (z : Fin (k+1) → TangentSpace I x) : Prop := P x (Fin.tail z)

omit [BoundarylessManifold I M] [CompleteSpace E]
variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem curve_with_velocity (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x) :
    ∃ γ : ℝ → M, ContMDiff Iᵣ I ∞ γ ∧ γ 0 = x ∧ (mfderiv Iᵣ I γ 0 (1:ℝ) : E) = w := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := I) g := fun z r =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z r
  exact ⟨intrinsicGeodesic g hE x w,intrinsicGeodesic_contMDiff g hE x w,
    intrinsicGeodesic_zero g hE x w,intrinsicGeodesic_mfderiv_zero g hE x w⟩

namespace TransportedSlots
variable {P : ∀ y : M, (Fin k → TangentSpace I y) → Prop}
  {A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) k}
  {z : Fin k → TangentSpace I x} (h : TransportedSlots g P A)
include h

theorem derivative (hz : P x z) (w : TangentSpace I x) :
    metricNabla0S g A x (Fin.cons w z) = 0 := by
  obtain ⟨γ,hγ,rfl,hw⟩ := curve_with_velocity g x w
  change mfderiv Iᵣ I γ 0 (1:ℝ) = w at hw
  subst w
  obtain ⟨V,hV,hp,he⟩ := h γ hγ z hz
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hd := stationary_derivative A hγ V (t := 0) (fun i => hp i 0 h₀)
  rw [hV] at hd
  refine (uniqueDiffOn_Icc zero_lt_one (0:ℝ) h₀).eq_deriv _
    hd.hasDerivWithinAt ?_
  exact (hasDerivWithinAt_const (0:ℝ) (Icc 0 1) (A (γ 0) z)).congr
    (fun t ht => (he t ht).2) (he 0 h₀).2

theorem prepend : TransportedSlots g (freeSlot P) (metricNabla0S g A) := by
  intro γ hγ y hy
  obtain ⟨V,hV,hp,he⟩ := h γ hγ (Fin.tail y) hy
  obtain ⟨U,hu,hd,hU⟩ := Construction.exists_parallel_transport_on_Icc g γ
    (N := 2) le_rfl (hγ.of_le (by decide)) zero_lt_one (y 0)
  let W : Fin (k+1) → ∀ t, TangentSpace I (γ t) := Fin.cons U V
  have hw (t) : (fun i => W i t) = Fin.cons (U t) (fun i => V i t) := by
    funext i; cases i using Fin.cases <;> rfl
  refine ⟨W,?_,?_,?_⟩
  · rw [hw,hu,hV,Fin.cons_self_tail]
  · intro i t ht
    cases i using Fin.cases with
    | zero => exact ⟨hd t ht,hU t ht⟩
    | succ i => exact hp i t ht
  intro t ht
  rw [hw]
  have hv := (he t ht).1
  refine ⟨by simpa only [freeSlot,Fin.tail_cons] using hv,?_⟩
  have hh := h.derivative (show P (γ 0) (Fin.tail y) from hy) (y 0)
  rw [Fin.cons_self_tail] at hh
  exact (h.derivative hv _).trans hh.symm

end TransportedSlots

end AncientKRF.TwoPlanes
end
