import FullKRF.WindowUniform
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedIntrinsicTimeJets
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower

/-! # Intrinsic mixed metric bounds on a closed time interval -/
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
    [IsManifold (𝓡 n) ∞ M] [T2Space M]

open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

/-- All time derivatives of the error are represented by smooth spatial
tensors. Both derivative orders range independently from zero to p. The
connection and norm at time t come from the comparison metric h t. -/
def MixedMetricBound (g h : ℝ → SmoothRiemannianMetric (𝓡 n) M)
    (K : Set M) (R δ : ℝ) (p : ℕ) : Prop :=
  ∃ D : ℕ → ℝ → Tensor0SField (I := 𝓡 n) (M := M) (n := ∞) 2,
    (∀ t, D 0 t = metricTensorField (g t) - metricTensorField (h t)) ∧
    (∀ q t, t ∈ Icc (-R) 0 → ∀ z : M,
      HasDerivWithinAt (fun s => D q s z) (D (q+1) t z) (Icc (-R) 0) t) ∧
    ∀ a ≤ p, ∀ q ≤ p, ∀ t ∈ Icc (-R) 0, ∀ z ∈ K,
      tensor02CovDerivNormWith (I := 𝓡 n) a (D q t) (h t) (h t) z ≤ δ

/-- The tensor in the bound is the iterated time derivative, including
the appropriate one-sided derivatives at the two endpoints. -/
theorem MixedMetricBound.actual {g h : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    {K : Set M} {R δ : ℝ} {p : ℕ} (H : MixedMetricBound g h K R δ p) (hR : 0 < R) :
    ∃ D : ℕ → ℝ → Tensor0SField (I := 𝓡 n) (M := M) (n := ∞) 2,
      (∀ q t, t ∈ Icc (-R) 0 → ∀ z : M,
        D q t z = iteratedDerivWithin q
          (fun s => metricTensorField (g s) z - metricTensorField (h s) z) (Icc (-R) 0) t) ∧
      ∀ a ≤ p, ∀ q ≤ p, ∀ t ∈ Icc (-R) 0, ∀ z ∈ K,
        tensor02CovDerivNormWith (I := 𝓡 n) a (D q t) (h t) (h t) z ≤ δ := by
  obtain ⟨D,h0,hd,hb⟩ := H
  refine ⟨D,?_,hb⟩
  intro q t ht z
  apply (DifferentialGeometry.Analysis.iteratedDerivWithin_eq_of_hasDerivWithinAt
    (uniqueDiffOn_Icc (neg_neg_of_pos hR)) _ (fun j s => D j s z)
    (fun j s hs => hd j s hs z) _ q ht).symm
  intro s _
  exact (congrArg (fun W : Tensor0SField (I := 𝓡 n) (M := M) (n := ∞) 2 => W z) (h0 s)).symm

end Paper
end AncientKRF
end
