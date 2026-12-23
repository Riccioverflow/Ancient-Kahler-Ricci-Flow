import KRFRank.NoncompactSixLimit
import KRFRank.DiskRay
import KRFRank.SprayComparison

/-! # A strict slice excludes a family of holomorphic curves on any marked backward limit -/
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

theorem Blowdown.no_spray (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (hn : ¬ CompactSpace M) {t : ℝ} (ht' : t ≤ 0)
    (hp : StrictBK (F.S.metric t) J)
    {Φ Ψ : Space W → P.M} (h₁ : Spray B Φ) (h₂ : Spray B Ψ)
    (he : ∀ z, z ≠ 0 → ∀ y, Ψ (z,y) = Φ (invChart z,y)) : False := by
  obtain ⟨_,_,D,_,_,_,hD⟩ := h.comparisons
  have hl : Compared V J D := by
    intro K hK
    filter_upwards [(hD K hK).2] with i hK'
    exact ⟨hK'.1,fun z hz => (hK'.2 z hz).1⟩
  obtain ⟨K,hK,hc,hd⟩ := h₁.compact_image h₂ he h.smooth hl (hs.kahler _ ht').square
  have hr := (h.rank_bounds_of_strict hs hn ht' hp P.basepoint).2
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  exact Sphere.Ray.no_compact_disks (F.complete t ht') (hs.kahler t ht') (hs.bk t ht')
    hn hp hd hc hK

end Backward
end AncientKRF
end
