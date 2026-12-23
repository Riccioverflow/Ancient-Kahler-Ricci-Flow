import KRFJets.Calculus
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.PeriodicComparison
import DifferentialGeometry.Geometry.Operator.Laplacian.MaximumPrinciple

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)

open Filter Set DifferentialGeometry.Analysis.Parabolic
open scoped Topology

/-- Only a spatial neighborhood and the preceding times on the central
line are needed. No smooth support in a full parabolic cylinder is required. -/
structure Support (S : SolutionFamily (I := I) (M := M)) (ρ : ℝ → M → ℝ)
    (K t : ℝ) (x : M) (p : ℝ → M → ℝ) : Prop where
  eq : p t x = ρ t x
  spatial : ∀ᶠ y in 𝓝 x, ρ t y ≤ p t y
  past : ∀ᶠ s in 𝓝[<] t, ρ s x ≤ p s x
  jet : ScalarJet S t x p (heat S t x p)
  lower : -K * ρ t x ≤ heat S t x p

omit [I.Boundaryless] [T2Space M] [CompleteSpace E] in
theorem ScalarJet.minimum {t r : ℝ} {x : M} {f : ℝ → M → ℝ}
    (j : ScalarJet S t x f r) (hz : f t x = 0)
    (hx : ∀ᶠ y in 𝓝 x, 0 ≤ f t y) (ht : ∀ᶠ s in 𝓝[<] t, 0 ≤ f s x) : r ≤ 0 := by
  have hm : IsLocalMin (f t) x := hx.mono fun _ hy => hz.trans_le hy
  have hl := laplacian_nonneg_of_isLocalMin (metricCov (S.metric t)) (S.metric t)
    (leviCivitaConnection_isMetricCompatible _) hm BoundarylessManifold.isInteriorPoint
    j.reg.first.self_of_nhds j.reg.first j.reg.grad
  have hd := deriv_nonpos_of_eventually_le_left j.eqn.1.differentiableAt
    (ht.mono fun _ h => hz.trans_le h)
  rw [← j.eqn.2]
  exact sub_nonpos.mpr (hd.trans hl)

end Harnack.Jets
end AncientKRF
