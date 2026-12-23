import FullKRF.FactorDistance

/-! # Isometry from two-sided cross-distance bounds on compact spaces -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u v
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false


namespace RealFactor
variable {k m j l : ℕ} (A : RealFactor.{u} k) (B : RealFactor.{v} j)

variable {X : Type u} [MetricSpace X] [CompactSpace X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y]

/-- Pointwise compactness suffices. Only the two cross-distance inequalities
are needed, so no regularity of the approximating maps is required. -/
theorem compact_isometry_of_pairs
    (h : ∀ δ : ℝ, 0 < δ → ∃ (f : X → Y) (g : Y → X), ∀ x y,
      dist (f x) y ≤ (1+δ) * (dist x (g y) + δ) ∧
      dist x (g y) ≤ (1+δ) * (dist (f x) y + δ)) :
    ∃ e : X ≃ Y, ∀ x y, dist (e x) (e y) = dist x y := by
  let S (t : Set.Ioi (0:ℝ)) : Set ((X → Y) × (Y → X)) :=
    {a | ∀ x y, dist (a.1 x) y ≤ (1+t.val)*(dist x (a.2 y)+t.val) ∧
      dist x (a.2 y) ≤ (1+t.val)*(dist (a.1 x) y+t.val)}
  have hc (t) : IsClosed (S t) := by
    unfold S
    simp only [Set.ofPred_forall,Set.ofPred_and]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    apply IsClosed.inter <;> apply isClosed_le <;> fun_prop
  have hn (t) : (S t).Nonempty := by
    obtain ⟨f,g,hfg⟩ := h t t.property
    exact ⟨(f,g),hfg⟩
  have hm {s t : Set.Ioi (0:ℝ)} (hst : s ≤ t) : S s ⊆ S t := by
    have hle : s.val ≤ t.val := hst
    have hp : 0 < s.val := s.property
    have ht : 0 < t.val := t.property
    intro a ha x y
    obtain ⟨hu,hv⟩ := ha x y
    exact ⟨hu.trans (by gcongr),hv.trans (by gcongr)⟩
  have hd : Directed (· ⊇ ·) S := fun s t =>
    ⟨min s t,hm (min_le_left s t),hm (min_le_right s t)⟩
  let : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,Set.mem_Ioi.mpr one_pos⟩⟩
  obtain ⟨⟨f,g⟩,hfg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hn (fun t => (hc t).isCompact) hc
  have tight (x : X) (y : Y) : dist (f x) y = dist x (g y) := by
    have hu : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
        dist (f x) y ≤ (1+t)*(dist x (g y)+t) ∧
        dist x (g y) ≤ (1+t)*(dist (f x) y+t) :=
      eventually_mem_nhdsWithin.mono fun t ht =>
        Set.mem_iInter.mp hfg (⟨t,ht⟩ : Set.Ioi (0:ℝ)) x y
    have lim (d : ℝ) :
        Tendsto (fun t : ℝ => (1+t)*(d+t)) (𝓝[>] 0) (𝓝 d) := by
      simpa using (show Continuous (fun t : ℝ => (1+t)*(d+t)) by fun_prop).continuousWithinAt
        (x := (0:ℝ)) (s := Ioi 0) |>.tendsto
    exact le_antisymm (ge_of_tendsto (lim _) (hu.mono fun _ ht => ht.1))
      (ge_of_tendsto (lim _) (hu.mono fun _ ht => ht.2))
  have hl : Function.LeftInverse g f := by
    intro x
    exact (dist_eq_zero.mp ((tight x (f x)).symm.trans (dist_self _))).symm
  have hr : Function.RightInverse g f := by
    intro y
    exact dist_eq_zero.mp ((tight (g y) y).trans (dist_self _))
  exact ⟨⟨f,g,hl,hr⟩,fun x y => (tight x (f y)).trans (by rw [hl y])⟩

end RealFactor

end Paper
end AncientKRF
end
