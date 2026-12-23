import KRFRank.SlotCommutator

/-! # Expansion of the curvature action on four and five covariant slots -/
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


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
variable {a b p q z w : TangentSpace I x}

variable [CompactSpace M] [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem TransportedSlots.curvature4
    {P : ∀ y : M, (Fin 4 → TangentSpace I y) → Prop}
    {A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 4}
    (h : TransportedSlots g P A) (hz : P x (vec4 u v z w)) (a b : TangentSpace I x) :
    A x (vec4 (K a b u) v z w) +
      A x (vec4 u (K a b v) z w) +
      A x (vec4 u v (K a b z) w) +
      A x (vec4 u v z (K a b w)) = 0 := by
  have hh := h.commutator hz a b
  have h0 (t : TangentSpace I x) : Function.update (vec4 (I := I) u v z w) 0 t =
      (vec4 (I := I) t v z w) := by funext i; fin_cases i <;> rfl
  have h1 (t : TangentSpace I x) : Function.update (vec4 (I := I) u v z w) 1 t =
      (vec4 (I := I) u t z w) := by funext i; fin_cases i <;> rfl
  have h2 (t : TangentSpace I x) : Function.update (vec4 (I := I) u v z w) 2 t =
      (vec4 (I := I) u v t w) := by funext i; fin_cases i <;> rfl
  have h3 (t : TangentSpace I x) : Function.update (vec4 (I := I) u v z w) 3 t =
      (vec4 (I := I) u v z t) := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_four] at hh
  rw [h0,h1,h2,h3] at hh
  exact hh

theorem TransportedSlots.curvature5
    {P : ∀ y : M, (Fin 5 → TangentSpace I y) → Prop}
    {A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 5}
    (h : TransportedSlots g P A) (hz : P x (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 u v z w))) (a b : TangentSpace I x) :
    A x (@Fin.cons 4 (fun _ => TangentSpace I x) (K a b p) (vec4 u v z w)) +
      A x (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (K a b u) v z w)) +
      A x (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 u (K a b v) z w)) +
      A x (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 u v (K a b z) w)) +
      A x (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 u v z (K a b w))) = 0 := by
  have hh := h.commutator hz a b
  have h0 (t : TangentSpace I x) : Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 0 t =
      (@Fin.cons 4 (fun _ => TangentSpace I x) t (vec4 (I := I) u v z w)) := by funext i; fin_cases i <;> rfl
  have h1 (t : TangentSpace I x) : Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 1 t =
      (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) t v z w)) := by funext i; fin_cases i <;> rfl
  have h2 (t : TangentSpace I x) : Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 2 t =
      (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u t z w)) := by funext i; fin_cases i <;> rfl
  have h3 (t : TangentSpace I x) : Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 3 t =
      (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v t w)) := by funext i; fin_cases i <;> rfl
  have h4 (t : TangentSpace I x) : Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 4 t =
      (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z t)) := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_succ,Fin.sum_univ_four] at hh
  change A x (Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 0 (K a b p)) +
    (A x (Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 1 (K a b u)) +
      A x (Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 2 (K a b v)) +
      A x (Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 3 (K a b z)) +
      A x (Function.update (@Fin.cons 4 (fun _ => TangentSpace I x) p (vec4 (I := I) u v z w)) 4 (K a b w))) = 0 at hh
  rw [h0,h1,h2,h3,h4] at hh
  simpa only [add_assoc] using hh


end AncientKRF.TwoPlanes
end
