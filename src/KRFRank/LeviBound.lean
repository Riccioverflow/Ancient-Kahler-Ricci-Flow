import KRFRank.Nonexact
import KRFSphere.LeviMetric

/-! # Comparing the Levi form with the ancient metrics -/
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


variable {g b : SmoothRiemannianMetric (𝓡 n) M} {ρ : M → ℝ} {D : ℝ}

/-- The ratio of the largest to the smallest eigenvalue is bounded by D.
Both the measuring metric b and the function ρ may vary with the scale. -/
def LeviBound (g : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (ρ : M → ℝ) (b : SmoothRiemannianMetric (𝓡 n) M) (D : ℝ) : Prop :=
  ∀ x, ∃ r > (0:ℝ), ∀ v : TangentSpace (𝓡 n) x,
    r * b.inner x v v ≤ levi g J ρ x v v ∧ levi g J ρ x v v ≤ D * r * b.inner x v v

omit [ConnectedSpace M] [SigmaCompactSpace M] in
theorem levi_comparable (hk : IsKahler g J) (hρ : StrictPSH g J ρ)
    (hd : LeviBound g J ρ b D) : ∃ q, ExactForm q J ∧ DistortionBound b q D := by
  obtain ⟨q,hq⟩ := hρ.levi_metric hk
  obtain ⟨α,hα⟩ := levi_primitive hk hρ.smooth
  refine ⟨q,⟨α,fun x v w => (hα x v w).trans (hq x _ _).symm⟩,fun x => ?_⟩
  obtain ⟨r,hr,he⟩ := hd x
  exact ⟨r,hr,fun v => by rw [hq]; exact he v⟩

theorem euclidean_of_levi_bound (h : F.KappaSolution J κ) (hd : 0 < D)
    (hf : ∃ᶠ T : ℝ in atTop, ∃ ρ, StrictPSH (F.S.metric 0) J ρ ∧
      LeviBound (F.S.metric 0) J ρ (F.S.metric (-T)) D) :
    ∀ p, ComplexEuclidean F J p := by
  apply euclidean_of_comparable_exact h hd
  exact hf.mono fun _ ⟨_,hρ,hb⟩ => levi_comparable (h.kahler _ le_rfl) hρ hb

/-- The quantifier over potentials is inside the quantifier over scales. -/
theorem flat_or_levi_degenerates (h : F.KappaSolution J κ) :
    (∀ p, ComplexEuclidean F J p) ∨
      ∀ D > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ ρ, StrictPSH (F.S.metric 0) J ρ →
        ¬ LeviBound (F.S.metric 0) J ρ (F.S.metric (-T)) D := by
  by_cases he : ∀ p, ComplexEuclidean F J p
  · exact Or.inl he
  refine Or.inr (fun D hd => ?_)
  by_contra! hb
  exact he (euclidean_of_levi_bound h hd hb)

end Backward
end AncientKRF
end
