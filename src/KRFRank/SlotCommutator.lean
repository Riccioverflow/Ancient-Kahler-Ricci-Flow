import KRFRank.TransportedSlots
import KRFRank.FormCommutator
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

/-! # Ricci commutation for tensor arguments preserved by parallel transport -/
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


variable {k : ℕ}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open RicciIdentity.Tensor0S

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem slot_ricci_identity (g : SmoothRiemannianMetric I M) (B : TF k) (x : M) :
    Tensor0SRicciIdentityAt (metricRm13 g) (B x)
      (metricNabla0S g (metricNabla0S g B) x) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  refine tensor0S_ricciIdentity_of_leviCivita g (metricRm13 g) B (metricNabla0S g B)
    (B x) (metricNabla0S g B x) _ (metricCurvatureSections g).rm13Realizes rfl rfl ?_
  constructor
  · intro y X slots
    exact (Iterated.totalNabla0S_realizes k (metricCov g) B
      (totalNabla0S_regularity k (metricCov g) (metricCov_smooth g) B)) X y slots
  intro X slots
  exact (Iterated.totalNabla0S_realizes (k+1) (metricCov g) (metricNabla0S g B)
    (totalNabla0S_regularity (k+1) (metricCov g) (metricCov_smooth g)
      (metricNabla0S g B))) X x slots


omit [I.Boundaryless] in
theorem slot_rm13 (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) (a b w : TangentSpace I x) :
    metricRm13 g x α (vec3 a b w) = α (fun _ => riemannOp (metricCov g) x a b w) := by
  rw [metricRm13_apply,metricRm13At,Curvature.CovariantDerivative.riemannCurvatureAt_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (metricCov g) (metricCov_smooth g),
    cotangentToDual_apply]

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem TransportedSlots.commutator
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
    exact h.prepend.derivative (by simpa only [freeSlot,Fin.tail_cons] using hz) w
  have hh := slot_ricci_identity g A x a b z
  rw [hd,hd,sub_zero,curvatureAction0SAt] at hh
  simpa only [slot_rm13,oneFormAtSlot0S_apply,neg_eq_zero] using hh.symm

end AncientKRF.TwoPlanes
end
