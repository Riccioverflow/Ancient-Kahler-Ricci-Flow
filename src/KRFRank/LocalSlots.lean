import KRFRank.MaximumTransport
import KRFRank.SlotCommutator
import DifferentialGeometry.Topology.Manifold.CurveExtension

/-! # Ricci commutation without compactness using smooth curves with prescribed initial velocity -/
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

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless] [T2Space M] in
theorem local_curve_with_velocity (x : M) (w : TangentSpace I x) :
    ∃ γ : ℝ → M, ContMDiff Iᵣ I ∞ γ ∧ γ 0 = x ∧ (mfderiv Iᵣ I γ 0 (1:ℝ) : E) = w := by
  obtain ⟨γ,hγ,_,he⟩ :=
    exists_contMDiff_curve_with_velocity_range_subset
      (I := I) BoundarylessManifold.isInteriorPoint w (univ_mem : univ ∈ 𝓝 x)
  exact ⟨γ,hγ,congrArg (fun q : TangentBundle I M => q.1) he,
    congrArg (fun q : TangentBundle I M => (q.2 : E)) he⟩

namespace TransportedSlots
variable {P : ∀ y : M, (Fin k → TangentSpace I y) → Prop}
  {A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) k}
  {z : Fin k → TangentSpace I x} (h : TransportedSlots g P A)
include h

omit [CompleteSpace E] in
theorem local_derivative (hz : P x z) (w : TangentSpace I x) :
    metricNabla0S g A x (Fin.cons w z) = 0 := by
  obtain ⟨γ,hγ,rfl,hw⟩ := local_curve_with_velocity x w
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

omit [CompleteSpace E] in
theorem local_prepend : TransportedSlots g (freeSlot P) (metricNabla0S g A) := by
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
  have hh := h.local_derivative (show P (γ 0) (Fin.tail y) from hy) (y 0)
  rw [Fin.cons_self_tail] at hh
  exact (h.local_derivative hv _).trans hh.symm

end TransportedSlots

open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open RicciIdentity.Tensor0S

theorem TransportedSlots.local_commutator
    {P : ∀ y : M, (Fin k → TangentSpace I y) → Prop}
    {A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) k}
    (h : TransportedSlots g P A) {z : Fin k → TangentSpace I x}
    (hz : P x z) (a b : TangentSpace I x) :
    ∑ i, A x (Function.update z i (riemannOp (metricCov g) x a b (z i))) = 0 := by
  have hd (w v : TangentSpace I x) :
      metricNabla0S g (metricNabla0S g A) x (metricTraceInput (I := I) w v z) = 0 := by
    have he : metricTraceInput (I := I) w v z = Fin.cons w (Fin.cons v z) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    rw [he]
    exact h.local_prepend.local_derivative (by simpa only [freeSlot,Fin.tail_cons] using hz) w
  have hh := slot_ricci_identity g A x a b z
  rw [hd,hd,sub_zero,curvatureAction0SAt] at hh
  simpa only [slot_rm13,oneFormAtSlot0S_apply,neg_eq_zero] using hh.symm

end AncientKRF.TwoPlanes
end
