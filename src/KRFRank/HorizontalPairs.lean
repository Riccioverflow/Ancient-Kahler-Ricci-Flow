import KRFRank.TangentPair

/-! # Smooth tensor tests on pairs of tangent vectors -/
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

local notation "TP" => TangentPair I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentPair I M)} {m : ℝ}


local notation "TM" => TangentBundle I M

def mixedOn (B : B₂) (p : TP) : ℝ := formAt B p.proj p.left p.right

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem continuous_mixed (B : B₂) : Continuous (mixedOn B) := by
  let b := fun p : TP => p.proj
  let V : Fin 2 → (p : TP) → TangentSpace I (b p) := ![fun p => p.left,fun p => p.right]
  have hb : Continuous b := TangentPair.continuous_proj
  have hv (i : Fin 2) : Continuous (fun p : TP => (⟨b p,V i p⟩ : TM)) := by
    fin_cases i
    · exact TangentPair.induces.continuous.fst
    · exact TangentPair.induces.continuous.snd
  have hc := continuous_section_apply_base (𝕜 := ℝ) (I := I) (M := M) (P := TP)
    (n := 2) b hb (fun p => B (b p)) (B.contMDiff.continuous.comp hb) V hv
  refine hc.congr fun p => ?_
  have he : (fun i => V i p) = vec2 (I := I) p.left p.right := by
    funext i; fin_cases i <;> rfl
  rw [he]
  rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] in
theorem continuous_mixed_derivative (g : SmoothRiemannianMetric I M)
    (B : B₂) (X : SmoothField I M) :
    Continuous (fun p : TP => metricNabla0S g B p.proj (vec3 (X p.proj) p.left p.right)) := by
  let b := fun p : TP => p.proj
  let A := metricNabla0S g B
  let V : Fin 3 → (p : TP) → TangentSpace I (b p) :=
    ![fun p => X (b p),fun p => p.left,fun p => p.right]
  have hb : Continuous b := TangentPair.continuous_proj
  have hv (i : Fin 3) : Continuous (fun p : TP => (⟨b p,V i p⟩ : TM)) := by
    fin_cases i
    · exact X.contMDiff.continuous.comp hb
    · exact TangentPair.induces.continuous.fst
    · exact TangentPair.induces.continuous.snd
  have hc := continuous_section_apply_base (𝕜 := ℝ) (I := I) (M := M) (P := TP)
    (n := 3) b hb (fun p => A (b p)) (A.contMDiff.continuous.comp hb) V hv
  refine hc.congr fun p => ?_
  have he : (fun i => V i p) = vec3 (I := I) (X p.proj) p.left p.right := by
    funext i; fin_cases i <;> rfl
  rw [he]
  rfl

structure HorizontalPairs (g : SmoothRiemannianMetric I M) (S : Set TP) : Prop where
  compact : IsCompact S
  unit : ∀ p ∈ S, weight g p.proj p.left p.right = 1
  projects : ∀ x : M, ∃ p ∈ S, p.proj = x
  test : ∀ p ∈ S, ∀ (B : B₂) (f : Fn), ∃ q ∈ S, mixedOn B p - f p.proj ≤ mixedOn B q - f q.proj ∧
    ∀ w, metricNabla0S g B q.proj (vec3 w q.left q.right) = mvfderiv (I := I) (f : M → ℝ) q.proj w

def nullPairs (g : SmoothRiemannianMetric I M) (J : TangentJ I M) : Set TP :=
  {p | weight g p.proj p.left p.right = 1 ∧
    bisec (paperRm g p.proj) (J p.proj) p.left p.right = 0}


end AncientKRF.TwoPlanes
end
