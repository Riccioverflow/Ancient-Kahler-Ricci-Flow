import KRFTailLimit.Kahler

noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace AtInfinity
open scoped Eternal
open Infinity
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train J κ)

variable {B} (c : Seed B)

theorem eternal_kappa : EternalKappaSolution (family c) (complex c) κ :=
  ⟨fun t => ⟨complete c t⟩,joint_smooth c,evolution c,kahler c,bk c,
    ⟨2 * (n : ℝ)^2,by positivity,bounded c⟩,noncollapsed c⟩

theorem peak : ScalarPeak (family c) (space c).basepoint :=
  ⟨normalized c,scalar_bounds c,critical c,nonflat c⟩

end AtInfinity
end AncientKRF
