import FullKRF.DensityContinuous
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Integrating the normalized pullback in the orientation of the parameter space -/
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
namespace FormPower

variable {d l : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}
    {K : TangentJ (𝓡 d) N} {f : M → N}
open MeasureTheory
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩


omit [SigmaCompactSpace M] [T2Space M] [T2Space N] in
def pull (H : SmoothRiemannianMetric (𝓡 d) N) (K : TangentJ (𝓡 d) N)
    (f : M → N) : Forms n M :=
  fun x => let D := (mfderiv (𝓡 n) (𝓡 d) f x).toLinearMap
           (form H K (f x)).compl₁₂ D D

omit [SigmaCompactSpace M] [T2Space M] in
theorem pull_regular (h : IsKahler H K) (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) :
    Regular (pull (n := n) H K f) := by
  intro u v
  have hc := hf.continuous_tangentMap (by simp)
  exact form_along h (v := fun x => mfderiv (𝓡 n) (𝓡 d) f x (u x))
    (w := fun x => mfderiv (𝓡 n) (𝓡 d) f x (v x)) hf.continuous
    (hc.comp u.contMDiff.continuous) (hc.comp v.contMDiff.continuous)

omit [SigmaCompactSpace M] [T2Space M] [T2Space N] [IsManifold (𝓡 n) ∞ M] in
theorem pull_scale (H : SmoothRiemannianMetric (𝓡 d) N) (K : TangentJ (𝓡 d) N)
    (f : M → N) (t : ℝ) (ht : 0 < t) (x : M) :
    pull (n := n) (scaleMetric t ht H) K f x = t • pull (n := n) H K f x := by
  ext v w
  simp [pull,form_apply,scaleMetric_inner]

/-- The integral of f*ω^l/l! with complex orientation on M. -/
def period (k : IsKahler G J) (hd : 2*l = n)
    (H : SmoothRiemannianMetric (𝓡 d) N) (K : TangentJ (𝓡 d) N) (f : M → N) :=
  ∫ x, density k hd x (pull (n := n) H K f x) ∂riemannianVolumeMeasure (𝓡 n) M G

omit [T2Space N] in
theorem period_scale (k : IsKahler G J) (hd : 2*l = n)
    (H : SmoothRiemannianMetric (𝓡 d) N) (K : TangentJ (𝓡 d) N) (f : M → N)
    (t : ℝ) (ht : 0 < t) :
    period k hd (scaleMetric t ht H) K f = t^l * period k hd H K f := by
  simp only [period,pull_scale,density_scale,integral_const_mul]

theorem pull_integrable [CompactSpace M] (k : IsKahler G J) (hd : 2*l = n)
    (h : IsKahler H K) (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) :
    Integrable (fun x => density k hd x (pull (n := n) H K f x)) (riemannianVolumeMeasure (𝓡 n) M G) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (𝓡 n) M G) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
  exact (density_continuous k hd (pull_regular h hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end FormPower

end Paper
end AncientKRF
end
