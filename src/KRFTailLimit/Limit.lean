import KRFTailLimit.Bisection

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

/-- At the marked point the origin of time is a genuine critical time. -/
theorem critical :
    HasDerivAt (fun t => Blowups.scalar (flow c) t (flow c).basepoint) 0 0 := by
  let f := fun t => Blowups.scalar (flow c) t (flow c).basepoint
  have h : IsLocalMax f 0 := by
    exact Eventually.of_forall fun t => (scalar_bounds c t (flow c).basepoint).2.trans_eq
      (normalized c).symm
  have hd : DifferentiableAt ℝ f 0 := differentiableWithinAt_univ.mp
    ((solves c).scalarTime (t := 0) (K := Set.univ) (Set.mem_univ _)
      (fun _ _ => Set.mem_univ _) (space c).basepoint)
  simpa only [h.deriv_eq_zero] using hd.hasDerivAt

end AtInfinity
end AncientKRF
