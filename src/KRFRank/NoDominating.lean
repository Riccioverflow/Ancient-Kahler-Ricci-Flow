import KRFRank.NoSpray
import KRFRank.FamilySpray

/-! # Exclusion from the two central rank conditions only -/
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
open Sphere.Dolbeault TwoPlanes

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W] [FiniteDimensional ℝ W]

theorem Blowdown.no_dominating (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (hn : ¬ CompactSpace M) {t : ℝ} (ht' : t ≤ 0)
    (hp : StrictBK (F.S.metric t) J)
    {Φ Ψ : Space W → P.M} (h₁ : DominatingChart B Φ) (h₂ : DominatingChart B Ψ)
    (he : ∀ z, z ≠ 0 → ∀ y, Ψ (z,y) = Φ (invChart z,y)) : False := by
  have he' (z : ℂ) (hz : z ≠ 0) (y : W) : Φ (z,y) = Ψ (invChart z,y) := by
    rw [he _ (invChart_ne hz),invChart_invChart hz]
  have hr₀ : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,ha,hb⟩ := (hr₀.and
    ((h₁.uniform.and h₂.uniform).filter_mono nhdsWithin_le_nhds)).exists
  exact h.no_spray hs hn ht' hp (h₁.spray h₂ he' hr ha hb) (h₂.spray h₁ he hr hb ha)
    (fun z hz y => he z hz (r • y))

end Backward
end AncientKRF
end
