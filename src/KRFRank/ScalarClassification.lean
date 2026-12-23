import KRFRank.IndecomposableEinstein
import KRFRank.ScalarPast

/-! # Classification of all compact κ-solutions with arbitrarily early spatially constant scalar curvature -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {l m : ℕ} {N X : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
  [IsManifold (𝓡 l) ∞ N] [T2Space N] [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric (𝓡 l) N} {k : SmoothRiemannianMetric (𝓡 m) X}
  {κ δ : ℝ}

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {a : ℝ}
local notation "Iₚ" => ModelWithCorners.prod (𝓡 l) (𝓡 m)

variable [SigmaCompactSpace N] [SigmaCompactSpace X] [SigmaCompactSpace M]
  [ConnectedSpace N] [ConnectedSpace X]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {A : TangentJ (𝓡 l) N} {B : TangentJ (𝓡 m) X}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


variable [CompactSpace M]

theorem AncientFlow.KappaSolution.theorem_3_3_of_scalar_past (h : F.KappaSolution J κ)
    (hr : ScalarPast F) : Classification F J := by
  induction n using Nat.strong_induction_on generalizing M κ with
  | ind n ih =>
    by_cases hh : n < 6
    · exact h.theorem_3_3_low_dim hh
    let : NeZero n := ⟨by omega⟩
    let : SimplyConnectedSpace M := h.simply_of_compact
    by_contra hf
    have hs (b : ℝ) (hb : b ≤ 0) : NoCompactSplit (F.S.metric b) := by
      intro l m _ _ N X _ _ _ _ _ _ _ _ _ _ _ _ g k e he
      obtain ⟨A,B,hj⟩ := holomorphic_of_positive e he (h.kahler b hb) (h.compact_ricci_positive b hb)
      have hd : l + m = n := by
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m)) =
            Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
          (e.mfderivToContinuousLinearEquiv (by simp)
            (Classical.arbitrary (N × X))).toLinearEquiv.finrank_eq
        simpa only [Module.finrank_prod,finrank_euclideanSpace_fin] using hdim
      obtain ⟨s,hs,L,R,c,d,hL,hR,ht⟩ := h.compact_split_before hb e hj he
      obtain ⟨hl,hr'⟩ := hr.factors (hs.trans hb) e ht
      have hl' := NeZero.ne l
      have hm' := NeZero.ne m
      have h₁ : Classification L A := ih l (by omega) hL hl
      have h₂ : Classification R B := ih m (by omega) hR hr'
      apply hf
      apply h.classification_iff_parallel_past.mpr
      intro t ht'
      exact ⟨s+t,add_le_of_nonpos_left (hs.trans hb),
        parallel_product e (ht t ht') (h₁.parallel ht') (h₂.parallel ht')⟩
    apply hf
    apply h.classification_iff_parallel_past.mpr
    intro t ht
    obtain ⟨a,ha,hc⟩ := hr t ht
    exact ⟨a,ha,(hs a (ha.trans ht)).parallel_scalar (ha.trans ht) h hc⟩

theorem AncientFlow.KappaSolution.classification_iff_scalar_past (h : F.KappaSolution J κ) :
    Classification F J ↔ ScalarPast F := by
  refine ⟨?_,h.theorem_3_3_of_scalar_past⟩
  intro hc t ht
  exact ⟨t,le_rfl,(hc.parallel ht).scalar_constant⟩

end AncientKRF
end
