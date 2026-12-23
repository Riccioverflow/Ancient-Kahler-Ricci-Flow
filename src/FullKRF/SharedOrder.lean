import FullKRF.ComponentBounds
import FullKRF.RealModuli

/-! # A common witness for Lemmas 2.4, 2.11 and equation (2.2) -/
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
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Geometry.Comparison.Volume

/-- The same numerical bound works for all three statements. The quantifiers
over the manifolds and metrics occur after the choice of C. -/
theorem common_order_bound (n : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [IsManifold (𝓡 n) ∞ X] [T2Space X] [SigmaCompactSpace X],
        (∀ {g : SmoothRiemannianMetric (𝓡 n) X} {f : C^∞⟮𝓡 n,X;ℝ⟯},
          RicciShrinker g f → SliceNoncollapsed g κ → ∀ p : X,
            Finite (FundamentalGroup X p) ∧ (Nat.card (FundamentalGroup X p) : ℝ) ≤ C) ∧
        (∀ {g : SmoothRiemannianMetric (𝓡 n) X}, InRealModuli g κ →
          ∀ P : RealPresentation g, Finite (coveringDeckGroup P.projection) ∧
            (Nat.card (coveringDeckGroup P.projection) : ℝ) ≤ C) ∧
        (∀ F : AncientFlow (𝓡 n) X, RealKappa F κ →
          Nonempty (SymmetricCover (F.S.metric 0)) → ∀ p : X,
            Finite (FundamentalGroup X p) ∧ (Nat.card (FundamentalGroup X p) : ℝ) ≤ C) := by
  refine ⟨commonBound n κ,commonBound_pos _ _,?_⟩
  intro X _ _ _ _ _
  refine ⟨?_,?_,?_⟩
  · intro g f h nc p
    exact lemma_2_4_at h nc p
  · intro g h P
    let : ConnectedSpace X := P.surj.connectedSpace P.cover.continuous
    exact ⟨P.finite,(eq_2_2 h P).trans (le_max_left _ _)⟩
  · intro F h hc p
    obtain ⟨P⟩ := hc
    let : ConnectedSpace X := P.surj.connectedSpace P.cover.continuous
    exact lemma_2_11 h ⟨P⟩ p

end Paper
end AncientKRF
end
