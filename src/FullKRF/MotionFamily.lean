import FullKRF.FiniteActions
import Mathlib.Topology.ContinuousMap.Compact

/-! # Compact parametrization of all isometries with continuous evaluation -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]
local notation "Iso" => X ≃ᵢ X
local notation "Probe" => C(X × X, ℝ)


omit [CompactSpace X] in
theorem joint {P : Type*} [TopologicalSpace P] (f : P → X ≃ᵢ X)
    (h : ∀ x, Continuous (fun p => f p x)) :
    Continuous (fun q : P × X => f q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : ContinuousAt (fun q : P × X => f q.1 p.2) p :=
    ((h p.2).comp continuous_fst).continuousAt
  have h₂ : ContinuousAt (fun q : P × X => q.2) p := continuousAt_snd
  filter_upwards [h₁.eventually (ball_mem_nhds _ (half_pos hε)),
    h₂.eventually (ball_mem_nhds _ (half_pos hε))] with q hq hx
  refine (dist_triangle _ (f q.1 p.2) _).trans_lt ?_
  rw [IsometryEquiv.dist_eq]
  exact (add_lt_add (mem_ball.mp hx) (mem_ball.mp hq)).trans_eq (add_halves ε)

def family (X : Type*) [MetricSpace X] : Set ((X → X) × (X → X)) :=
  {p | ∀ x y, dist (p.1 x) y = dist x (p.2 y)}

theorem family_compact (X : Type*) [MetricSpace X] [CompactSpace X] :
    IsCompact (family X) := by
  apply IsClosed.isCompact
  simp only [family,ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)

omit [CompactSpace X] in
theorem family_left (p : family X) (x : X) : p.val.2 (p.val.1 x) = x :=
  (dist_eq_zero.mp ((p.property x (p.val.1 x)).symm.trans (dist_self _))).symm

omit [CompactSpace X] in
theorem family_right (p : family X) (y : X) : p.val.1 (p.val.2 y) = y :=
  dist_eq_zero.mp ((p.property (p.val.2 y) y).trans (dist_self _))

def member (p : family X) : Iso where
  toEquiv := ⟨p.val.1,p.val.2,family_left p,family_right p⟩
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [p.property, family_left]

omit [CompactSpace X] in
theorem represented (g : Iso) : ∃ p : family X, member p = g := by
  have he : ((g : X → X),(g.symm : X → X)) ∈ family X := by
    intro x y
    change dist (g x) y = dist x (g.symm y)
    rw [← g.dist_eq x (g.symm y),g.apply_symm_apply]
  exact ⟨⟨_,he⟩,IsometryEquiv.ext fun _ => rfl⟩

omit [CompactSpace X] in
theorem eval : Continuous (fun q : family X × X => member q.1 q.2) := by
  apply joint
  intro x
  exact (continuous_apply x).comp (continuous_fst.comp continuous_subtype_val)

end Motion

end Conjugacy

end Paper
end AncientKRF
end
