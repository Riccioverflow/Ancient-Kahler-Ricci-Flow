import KRFRank.PositiveShrinkLimit
import KRFRank.ShrinkerRigidityFour

/-! # Classification of κ-solutions in complex dimension two -/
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

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

theorem classified_four (h : F.KappaSolution J κ) (hd : n = 4) :
    Classification F J := by
  subst n
  by_contra hf
  let : CompactSpace M := (h.positive_of_failure_four rfl hf).1
  let T (i : ℕ) := (i:ℝ) + 1
  have ht : ∀ i, 0 < T i := by intro i; unfold T; positivity
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨P,B,f,V,hb,hc,_,_,hpos,_,⟨x,y,hxy⟩,_⟩ :=
    positive_shrinker_of_failure_four h rfl hf (Classical.arbitrary M) ht hu
  let : CompactSpace P.M := hc
  let : ConnectedSpace P.M := hb.shrinker.connected
  exact hxy (Soliton.positive_shrinker_constant_four hb.shrinker.complete hb.shrinker.kahler
    hb.shrinker.soliton hb.normalized hpos hb.shrinker.bk x y)

end Backward
end AncientKRF
end
