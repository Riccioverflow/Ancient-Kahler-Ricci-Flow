import KRFRank.Reflection

/-! # Point reflections on arbitrarily early slices determine the whole flow -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


namespace Symmetry
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}


variable [NeZero n]

theorem Reflection.later (h : F.KappaSolution J κ) {a b : ℝ}
    (hs : Reflection (F.S.metric a) p s) (hab : a ≤ b) (hb : b ≤ 0) :
    Reflection (F.S.metric b) p s := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  exact ⟨hs.fixed,hs.neg,h.preserve_isometry hab hb s hs.iso⟩

/-- Reflection times may depend on the point. No compatibility between
the diffeomorphisms on different slices is required. -/
theorem fixed_reflection (h : F.KappaSolution J κ)
    (he : ∀ t ≤ 0, ∃ a ≤ t, ∃ s, Reflection (F.S.metric a) p s) :
    ∃ s, ∀ t ≤ 0, Reflection (F.S.metric t) p s := by
  obtain ⟨a,ha,s,hs⟩ := he 0 le_rfl
  refine ⟨s,fun t ht => ?_⟩
  obtain ⟨b,hb,r,hr⟩ := he t ht
  have eq := (hs.later h ha le_rfl).unique (hr.later h (hb.trans ht) le_rfl)
  rw [eq]
  exact hr.later h hb ht

theorem compact_iff_early [CompactSpace M] (h : F.KappaSolution J κ) :
    CompactHermitianSymmetric F J ↔
      ∀ p : M, ∀ t ≤ 0, ∃ a ≤ t, ∃ s, Reflection (F.S.metric a) p s := by
  constructor
  · intro hs p t ht
    obtain ⟨s,hp,_,hd,_,hg⟩ := hs.2.2.2 p
    exact ⟨t,le_rfl,s,hp,hd,hg t ht⟩
  intro hr
  apply compact_symmetric_of_involutions h.kahler
  intro p
  obtain ⟨s,hs⟩ := fixed_reflection h (hr p)
  have ht := hs 0 le_rfl
  exact ⟨s,ht.fixed,ht.involutive,ht.neg,fun t h' => (hs t h').iso⟩

end Symmetry
end AncientKRF
end
