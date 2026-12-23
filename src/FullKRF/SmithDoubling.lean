import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Binary refinement of covers along reflected curves -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000

open Topology Filter Metric
namespace Doubling
variable [MetricSpace X] {p q : X} {S : X → X} {R r : ℝ} {γ : ℝ → X}

structure Mirror (S : X → X) (p : X) (R r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ R
  expand : ∀ x, dist x p < R → dist x (S x) = 2 * dist x p
  two : ∃ q, ∀ x, dist x (S x) < r → dist x p < R/2 ∨ dist x q < R/2

theorem mirror [CompactSpace X] (ht : Continuous S) (hp : 0 < R)
    (he : ∀ x, dist x p < R → dist x (S x) = 2 * dist x p)
    (hf : ∀ x, S x = x → x = p ∨ x = q) :
    ∃ r, Mirror S p R r := by
  let K := {x | R/2 ≤ dist x p ∧ R/2 ≤ dist x q}
  have hk : IsCompact K := IsClosed.isCompact
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  by_cases hn : K.Nonempty
  · obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn hn (continuous_id.dist ht).continuousOn
    have h : 0 < dist y (S y) := by
      apply dist_pos.mpr
      intro hh
      rcases hf y hh.symm with h|h
      · have h₁ := hy.1
        rw [h,dist_self] at h₁
        exact (half_pos hp).not_ge h₁
      have h₂ := hy.2
      rw [h,dist_self] at h₂
      exact (half_pos hp).not_ge h₂
    refine ⟨min R (dist y (S y)),lt_min hp h,min_le_left _ _,he,q,?_⟩
    intro x hx
    by_contra! h'
    exact (lt_min_iff.mp hx).2.not_ge (hm (show x ∈ K from h'))
  refine ⟨R,hp,le_rfl,he,q,?_⟩
  intro x _
  by_contra! h
  exact hn ⟨x,h⟩

structure Orbit (γ : ℝ → X) (S : X → X) (p : X) (R : ℝ) : Prop where
  cont : Continuous γ
  diff : ∀ s t, dist (γ s) (γ t) = dist (γ (s-t)) p
  neg : ∀ s, S (γ s) = γ (-s)
  local_eq : ∀ s, |s| ≤ R → dist (γ s) p = |s|

def Cover (γ : ℝ → X) (d : ℝ) (N : ℕ) :=
  ∃ f : ℝ → Fin N, ∀ t u, f t = f u → dist (γ t) (γ u) < d

theorem initial_cover [CompactSpace X] (hr : 0 < r) :
    ∃ N, ∀ γ : ℝ → X, Cover γ r N := by
  obtain ⟨U,_,hU,hc⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hr)
  let : Fintype U := hU.fintype
  refine ⟨Fintype.card U,fun γ => ?_⟩
  have hh (t : ℝ) : ∃ u : U, dist (γ t) (u : X) < r/2 := by
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hc (mem_univ (γ t)))
    exact ⟨⟨x,hx⟩,h⟩
  choose f hf using hh
  refine ⟨fun t => Fintype.equivFin U (f t),?_⟩
  intro t u h
  have he := (Fintype.equivFin U).injective h
  have ht := hf t
  rw [he] at ht
  exact (dist_triangle_right _ _ (f u : X)).trans_lt (by linarith only [ht,hf u])

theorem Orbit.double (h : Orbit γ S p R) (t u : ℝ) :
    dist (γ (2*t)) (γ (2*u)) = dist (γ (t-u)) (S (γ (t-u))) := by
  rw [h.neg,h.diff,h.diff,show 2*t-2*u = (t-u) - -(t-u) by ring]

end Doubling

end AncientKRF.Paper.Smith
end
