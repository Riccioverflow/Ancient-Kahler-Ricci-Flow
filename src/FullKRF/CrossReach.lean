import FullKRF.CrossMatches
import FullKRF.CrossExtend

/-! # Uniform extension radius implies global continuation of a tangent match -/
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

variable {n : ℕ} {M : Type u} [MetricSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  


namespace Paper.Cross
variable {N : Type*} [MetricSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]  {k : SmoothRiemannianMetric (𝓡 n) N}
open Geodesic.Naturality.LocalIsometry

local notation "I" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M} {p : M} {s r : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M}

open Filter TopologicalSpace
open scoped Topology

variable {U : Set M} {a b : M → N}



local notation "En" => EuclideanSpace ℝ (Fin n)

theorem reach [SimplyConnectedSpace M] {ρ : ℝ} (hr : 0 < ρ)
    (make : ∀ (p : M) (q : N) (L : En ≃L[ℝ] En), Matches g k p q L →
      ∃ a : M → N, a p = q ∧ (mfderiv I I a p : En →L[ℝ] En) = L.toContinuousLinearMap ∧
        ∀ x ∈ Metric.ball p ρ, IsoAt g k x a) {q : N} {L : En ≃L[ℝ] En}
    (hm : Matches g k p q L) :
    ∃ a : M → N, a p = q ∧ (mfderiv I I a p : En →L[ℝ] En) = L.toContinuousLinearMap ∧
      ∀ x, IsoAt g k x a := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace En M
  have he : ExtendsLocally g k := by
    intro x
    obtain ⟨U,⟨ho,hx,hU⟩,hu⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
      (Metric.ball_mem_nhds x (half_pos hr))
    refine ⟨U,hx,ho,hU.isConnected.isPreconnected,fun y hy a ha => ?_⟩
    obtain ⟨L,hl,hd⟩ := iso_matches ha
    obtain ⟨b,hb,hb',hi⟩ := make y (a y) L hl
    refine ⟨b,fun z hz => hi z ?_,Prod.ext hb (hb'.trans hd)⟩
    have h₁ := Metric.mem_ball.mp (hu hy)
    have h₂ := Metric.mem_ball.mp (hu hz)
    rw [Metric.mem_ball]
    linarith only [dist_triangle_right z y x,h₁,h₂]
  obtain ⟨a,hp,hd,hi⟩ := make p q L hm
  obtain ⟨f,hf,heq⟩ := he.global (eventually_of_mem (Metric.ball_mem_nhds p hr) hi)
  exact ⟨f,(congrArg Prod.fst heq).trans hp,(congrArg Prod.snd heq).trans hd,hf⟩

end Paper.Cross
end AncientKRF
end
