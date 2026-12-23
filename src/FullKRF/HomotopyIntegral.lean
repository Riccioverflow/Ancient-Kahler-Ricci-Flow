import FullKRF.MovingDerivative
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport

/-! # Invariance of Kähler periods along smooth homotopies -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
open MeasureTheory
local instance motionMeasure : MeasurableSpace M := borel M
local instance motionBorel : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
variable {A : ℝ × M → N} [CompactSpace M]


theorem period_stationary (k : IsKahler G J) (hd : 2*l = n) (h : IsKahler H K)
    (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) (t : ℝ) :
    HasDerivAt (fun s => period k hd H K (fun x => A (s,x))) 0 t := by
  let μ := riemannianVolumeMeasure (𝓡 n) M G
  let : IsFiniteMeasureOnCompacts μ :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  have hi := time_integral μ (profile_smooth k hd h hA) t
  simp only [profile_time k hd h hA] at hi
  have he := Global.integral_divergence_eq_zero_of_compact G
    (fluxField k hd h (slice_smooth hA t) (velocity_along hA t))
  unfold μ at hi
  rw [he] at hi
  exact hi

/-- The integral of the normalized pullback power of a Kähler form over
a compact complex manifold is independent of the homotopy parameter. -/
theorem period_homotopy (k : IsKahler G J) (hd : 2*l = n) (h : IsKahler H K)
    (hA : ContMDiff ((𝓘(ℝ)).prod (𝓡 n)) (𝓡 d) ∞ A) (t s : ℝ) :
    period k hd H K (fun x => A (t,x)) = period k hd H K (fun x => A (s,x)) :=
  is_const_of_deriv_eq_zero
    (fun r => (period_stationary k hd h hA r).differentiableAt)
    (fun r => (period_stationary k hd h hA r).deriv) t s

end FormPower

end Paper
end AncientKRF
end
