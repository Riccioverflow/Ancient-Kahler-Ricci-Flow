import KRFRank.Tamed

/-! # The strict PSH case in complex dimension at most two -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere


variable {q : SmoothRiemannianMetric (𝓡 n) M} {ρ : M → ℝ}

theorem flat_or_large_exact (hs : F.KappaSolution J κ) (he : ExactForm q J) :
    (∀ p, ComplexEuclidean F J p) ∨ 6 ≤ n := by
  let T (i : ℕ) := (i:ℝ) + 1
  have ht : ∀ i, 0 < T i := by intro i; unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  rcases flat_or_blowdown hs (Classical.arbitrary M) ht hu with hf | ⟨P,B,u,V,h⟩
  · exact Or.inl hf
  obtain ⟨h₁,h₂⟩ := h.rank_of_exact hs he P.basepoint
  exact Or.inr (by omega)

theorem euclidean_of_small_exact (hs : F.KappaSolution J κ) (he : ExactForm q J)
    (hd : n < 6) : ∀ p, ComplexEuclidean F J p :=
  (flat_or_large_exact hs he).resolve_right (not_le_of_gt hd)

theorem euclidean_of_small_psh (hs : F.KappaSolution J κ)
    (hr : StrictPSH (F.S.metric 0) J ρ) (hd : n < 6) :
    ∀ p, ComplexEuclidean F J p := by
  obtain ⟨q,hq⟩ := Dolbeault.of_strict (hs.kahler 0 le_rfl) hr
  exact euclidean_of_small_exact hs (q := q) hq hd

end Backward

open Backward
open scoped Eternal
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.theorem_3_3_of_small_psh (hs : F.KappaSolution J κ)
    {ρ : M → ℝ} (hr : Sphere.StrictPSH (F.S.metric 0) J ρ) (hd : n < 6) :
    Classification F J :=
  Or.inl (euclidean_of_small_psh hs hr hd)

end AncientKRF
end
