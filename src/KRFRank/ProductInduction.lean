import KRFRank.ProductKappa
import KRFRank.LowRank

/-! # Passing classification from lower-dimensional compact factors back to the original flow -/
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

/-- The compact obstruction in a specified real dimension. -/
def CompactFailure (d : ℕ) : Prop :=
  ∃ (c : ℝ) (B : RicciFactor.{u} d c), CompactSpace B.N ∧ ¬ Classification B.flow B.complex

theorem AncientFlow.KappaSolution.compact_failure [CompactSpace M]
    (h : F.KappaSolution J κ) (hf : ¬ Classification F J) : CompactFailure.{u} n := by
  let : SimplyConnectedSpace M := h.simply_of_compact
  let C : RicciFactor.{u} n κ :=
    { N := M, flow := F, complex := J, solution := h, positive := h.compact_ricci_positive }
  exact ⟨κ,C,(inferInstance : CompactSpace M),hf⟩

theorem CompactFailure.large (h : CompactFailure.{u} n) : 6 ≤ n ∧ Even n := by
  obtain ⟨c,B,_,hf⟩ := h
  exact ⟨le_of_not_gt fun hn => hf (B.solution.theorem_3_3_low_dim hn),B.even⟩

theorem AncientFlow.KappaSolution.classification_of_compact_split [CompactSpace N] [CompactSpace X]
    [NeZero l] [NeZero m] (h : F.KappaSolution J κ) {b : ℝ} (hb : b ≤ 0)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M) (hj : Preserves e J A B)
    (he : pullbackMetricCross (F.S.metric b) e = g.prod k)
    (hl : ¬ CompactFailure.{u} l) (hm : ¬ CompactFailure.{u} m) :
    Classification F J := by
  let : CompactSpace M := e.surjective.compactSpace e.contMDiff.continuous
  obtain ⟨s,hs,L,R,c,d,hL,hR,ht⟩ := h.compact_split_before hb e hj he
  have h₁ : Classification L A := by
    by_contra hn
    exact hl (hL.compact_failure hn)
  have h₂ : Classification R B := by
    by_contra hn
    exact hm (hR.compact_failure hn)
  apply h.classification_iff_parallel_past.mpr
  intro t ht'
  exact ⟨s+t,add_le_of_nonpos_left (hs.trans hb),
    parallel_product e (ht t ht') (h₁.parallel ht') (h₂.parallel ht')⟩

theorem AncientFlow.KappaSolution.theorem_3_3_of_small_factors [CompactSpace N] [CompactSpace X]
    [NeZero l] [NeZero m] (h : F.KappaSolution J κ) {b : ℝ} (hb : b ≤ 0)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M) (hj : Preserves e J A B)
    (he : pullbackMetricCross (F.S.metric b) e = g.prod k)
    (hl : l < 6) (hm : m < 6) : Classification F J :=
  h.classification_of_compact_split hb e hj he
    (fun hh => hl.not_ge hh.large.1) (fun hh => hm.not_ge hh.large.1)

end AncientKRF
end
