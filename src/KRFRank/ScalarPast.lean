import KRFRank.CompactReduction

/-! # Arbitrarily early slices of constant scalar curvature pass to both compact factors -/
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


def ScalarPast (F : AncientFlow (𝓡 n) M) : Prop :=
  ∀ t ≤ (0:ℝ), ∃ a ≤ t, ∀ x y, F.S.scalar a x = F.S.scalar a y

omit [ConnectedSpace M] in
theorem ScalarPast.factors (h : ScalarPast F)
    {L : AncientFlow (𝓡 l) N} {R : AncientFlow (𝓡 m) X} {s : ℝ} (hs : s ≤ 0)
    (e : (N × X) ≃ₘ⟮Iₚ,𝓡 n⟯ M)
    (he : ∀ t ≤ 0, pullbackMetricCross (F.S.metric (s+t)) e =
      (L.S.metric t).prod (R.S.metric t)) : ScalarPast L ∧ ScalarPast R := by
  have ha (t : ℝ) (ht : t ≤ 0) :
      ∃ a ≤ t, ∀ x y z w, L.S.scalar a x + R.S.scalar a y = L.S.scalar a z + R.S.scalar a w := by
    obtain ⟨r,hr,hc⟩ := h (s+t) (add_nonpos hs ht)
    let a := r-s
    have h₁ : a ≤ t := by unfold a; linarith
    have h₂ := he a (h₁.trans ht)
    rw [show s+a = r by unfold a; ring] at h₂
    refine ⟨a,h₁,fun x y z w => ?_⟩
    have hh : metricScalarAt (F.S.metric r) (e (x,y)) = metricScalarAt (F.S.metric r) (e (z,w)) :=
      hc _ _
    rw [← metricScalar_cross (F.S.metric r) e,← metricScalar_cross (F.S.metric r) e,
      h₂,metricScalarAt_productMetric,metricScalarAt_productMetric] at hh
    exact hh
  constructor
  · intro t ht
    obtain ⟨a,hl,hc⟩ := ha t ht
    exact ⟨a,hl,fun x z => add_right_cancel (hc x (Classical.arbitrary X) z _)⟩
  intro t ht
  obtain ⟨a,hl,hc⟩ := ha t ht
  exact ⟨a,hl,fun y w => add_left_cancel (hc (Classical.arbitrary N) y _ w)⟩

end AncientKRF
end
