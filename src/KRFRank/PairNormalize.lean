import KRFRank.UnitPairRange
import KRFRank.PairTouch
import KRFRank.ParabolicContact
import KRFRank.PairTouchAlong

/-! # Extending unit-pair maximizers and test bounds to the full fibers -/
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


local notation "Vx" => TangentSpace I x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "W" => weight g x u v
local notation "A" => vec4 (I := I) u (J x u) v (J x v)
variable {f : C^∞⟮I,M;ℝ⟯} {K b ε t C r N : ℝ}

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [T2Space M] in
theorem normalized_form (B : B₂) (hu : 0 < W) :
    formAt B x (normalPair g x u v • u) (normalPair g x u v • v) = formAt B x u v / W := by
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← pow_two,normalPair_sq hu,div_eq_inv_mul]

omit [BoundarylessManifold I M] in
theorem normalized_objective (hk : IsKahler g J) (B : B₂) (f : Fn) (ε K b : ℝ) (hu : 0 < W) :
    let a := normalPair g x u v
    pairObjective g J B f ε K b x (a • u) (a • v) = pairObjective g J B f ε K b x u v := by
  dsimp only
  have he (z w : Vx) :
      metricRm04 g x (vec4 z (j z) w (j w)) = -bisec T (j) z w := by
    simp only [bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply,neg_neg]
  rw [pairObjective,pairObjective,normalPair_unit hu,normalized_form B hu,he,he,
    (hk.identities x).scale_pair (paperRm_smul g x),pairTest,pairTest,one_pow,div_one,div_one]
  congr 1
  rw [show normalPair g x u v ^ 4 = (normalPair g x u v ^ 2)^2 by ring,normalPair_sq hu,
    inv_pow,div_eq_inv_mul,mul_neg]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem objective_at_unit (J : TangentJ I M) (B : B₂) (f : Fn) (N C t r : ℝ) (hu : W = 1) :
    pairObjective g J B f (N^2)⁻¹ (N^2) (C+N*(t-r)^2) x u v =
      peak N C r t (bisec T (J x) u v) (formAt B x u v - f x) := by
  rw [pairObjective,pairTest,hu,one_pow,div_one,div_one,peak,boost_shift _ _ _ (f x)]
  simp only [bisec,paperRm,metricRm04StandardAt_apply,metricRm04_apply,neg_neg]

variable [SigmaCompactSpace M] {F : AncientFlow I M} {a d : ℝ}

omit [BoundarylessManifold I M] in
theorem pair_form_bound [CompactSpace M] (F : AncientFlow I M) (B : B₂) (a : ℝ) (hd : d < 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc a d, ∀ y : M, ∀ z w,
      |formAt B y z w| ≤ C * weight (F.S.metric s) y z w := by
  have hc := pairRange_compact F (a := a) hd (fun _ y z w => |formAt B y z w|)
    (fun _ _ _ _ _ _ hb _ hz hw => (form_cont B hb hz hw).abs)
  obtain ⟨C,hC⟩ := hc.bddAbove
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro s hs y z w
  by_cases hp : 0 < weight (F.S.metric s) y z w
  · have hh := hC (show _ ∈ pairRange F a d (fun _ y z w => |formAt B y z w|) from
      ⟨s,hs,y,_,_,normalPair_unit hp,rfl⟩)
    dsimp only at hh
    rw [normalized_form B hp,abs_div,abs_of_pos hp] at hh
    exact (div_le_iff₀ hp).mp (hh.trans (le_max_left _ _))
  rw [weight_pos_iff,not_or,not_not,not_not] at hp
  simp [hp.1,hp.2,weight]


end AncientKRF.TwoPlanes
end
