import KRFRank.UnitBisections
import KRFRank.LeviDimension

/-! # Uniform Frankel threshold on a compact manifold -/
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


theorem lower_bisection [CompactSpace M] (hk : IsKahler g J) (hs : StrictBK g J) :
    ∃ b : ℝ, 0 < b ∧ LowerBK g J b := by
  have hl : ∃ b : ℝ, 0 < b ∧ ∀ p ∈ unitPairs g,
      b ≤ bisec (paperRm g p.proj) (J p.proj) p.left p.right := by
    rcases (unitPairs g).eq_empty_or_nonempty with he|he
    · exact ⟨1,one_pos,fun p hp => False.elim (by rw [he] at hp; exact hp)⟩
    obtain ⟨p,⟨hu,hv⟩,hm⟩ := (compact_unitPairs g).exists_isMinOn he
      (continuous_bisection hk).continuousOn
    refine ⟨_,hs p.proj p.left p.right ?_ ?_,fun q hq => hm hq⟩
    · intro hz
      simp [hz] at hu
    intro hz
    simp [hz] at hv
  obtain ⟨b,hb,hl⟩ := hl
  refine ⟨b,hb,fun x u v hu => ?_⟩
  have h := hk.identities x
  rw [h.b_symm]
  by_cases hz : v = 0
  · have e := h.bisec_smul (paperRm_smul g x) 0 (0 : TangentSpace I x) u
    simpa [hz] using e.symm.le
  obtain ⟨a,ha,he⟩ := unit_scale hz g
  have hh := hl ⟨x,u,a • v⟩ ⟨hu,he⟩
  change b ≤ bisec (paperRm g x) (J x) u (a • v) at hh
  rw [h.b_symm,h.bisec_smul (paperRm_smul g x)] at hh
  simp only [map_smul,smul_apply,smul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  exact (show a^2 * (b * g.inner x v v) = b by
    linear_combination b * he).le.trans hh


end AncientKRF.Frankel
end
