import KRFRank.SlantedPair
import KRFRank.TangentPair

/-! # Compactness and continuity on pairs of unit vectors -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Frankel
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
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


open Harnack.Local Harnack Harnack.Jets
open Topology


local notation "TP" => TangentPair I M


def unitPairs (g : SmoothRiemannianMetric I M) : Set TP :=
  {p | g.inner p.proj p.left p.left = 1 ∧ g.inner p.proj p.right p.right = 1}

omit [I.Boundaryless] [CompleteSpace E] in
theorem compact_unitPairs [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    IsCompact (unitPairs g) := by
  apply TangentPair.induces.isCompact_iff.mpr
  have he : TangentPair.bundles '' unitPairs g = unitVectors g ×ˢ unitVectors g ∩
      {z : TM × TM | z.1.proj = z.2.proj} := by
    ext ⟨⟨x,u⟩,⟨y,v⟩⟩
    constructor
    · rintro ⟨p,hp,h⟩
      rw [← h]
      exact ⟨hp,rfl⟩
    rintro ⟨⟨hu,hv⟩,h⟩
    change x = y at h
    subst y
    exact ⟨⟨x,u,v⟩,⟨hu,hv⟩,rfl⟩
  rw [he]
  have hc := FiberBundle.continuous_proj E (TangentSpace I : M → Type _)
  exact ((compact_unitVectors g).prod (compact_unitVectors g)).inter_right
    (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd))

omit [CompleteSpace E] [I.Boundaryless] in
theorem continuous_rotation (hk : IsKahler g J) :
    Continuous (fun p : TM => (⟨p.proj,J p.proj p.2⟩ : TM)) :=
  continuous_iff_continuousAt.mpr fun p =>
    TangentPair.slot_bundle (FiberBundle.continuous_proj E (TangentSpace I))
      ((tautological_slot p).rotate hk)

omit [I.Boundaryless] in
theorem continuous_bisection (hk : IsKahler g J) :
    Continuous (fun p : TP => bisec (paperRm g p.proj) (J p.proj) p.left p.right) := by
  let b := fun p : TP => p.proj
  let A := metricRm04 g
  let V : Fin 4 → (p : TP) → TangentSpace I (b p) := ![fun p => p.left,
    fun p => J p.proj p.left,fun p => p.right,fun p => J p.proj p.right]
  have hb : Continuous b := TangentPair.continuous_proj
  have hv (i : Fin 4) : Continuous (fun p : TP =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (b p) (V i p)) := by
    fin_cases i
    · exact TangentPair.induces.continuous.fst
    · exact (continuous_rotation hk).comp TangentPair.induces.continuous.fst
    · exact TangentPair.induces.continuous.snd
    · exact (continuous_rotation hk).comp TangentPair.induces.continuous.snd
  have hA : Continuous (fun p : TP =>
      TotalSpace.mk' (Tensor0SModel 4 ℝ E) (E := fun y : M => Tensor0SSpace 4 I y)
        (b p) (A (b p))) := A.contMDiff.continuous.comp hb
  have hc := continuous_section_apply_base (𝕜 := ℝ) (I := I) (M := M) (P := TP)
    (n := 4) b hb (fun p => A (b p)) hA V hv
  refine hc.neg.congr fun p => ?_
  have he : (fun i => V i p) = vec4 (I := I) p.left (J p.proj p.left)
      p.right (J p.proj p.right) := by
    funext i; fin_cases i <;> rfl
  simp only [Pi.neg_apply,he]
  rfl


end AncientKRF.Frankel
end
