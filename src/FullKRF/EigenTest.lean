import FullKRF.RicciTraceBound

/-! # Testing a symmetric endomorphism on eigenvectors in the tangent metric -/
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
open Symmetry TwoPlanes KahlerIdentities
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open RicciIdentity.Tensor0S
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open TensorNabla
omit [SigmaCompactSpace M]
namespace CurvatureTrace
variable {x : M}
local notation "𝒯" => TangentSpace (𝓡 n) x
local notation "ℛ" => riemannOp (metricCov G) x


omit [T2Space M] in
theorem test_eigen (A : Module.End ℝ 𝒯) (hs : ∀ y z, G.inner x (A y) z = G.inner x y (A z))
    (h : ∀ v, v ≠ 0 → ∀ c : ℝ, A v = c • v → 0 ≤ c) (v : 𝒯) :
    0 ≤ G.inner x (A v) v := by
  classical
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := 𝓡 n) G x).metric
  let : InnerProductSpace.Core Real (𝒯) := D.toCore
  let : NormedAddCommGroup (𝒯) :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real (𝒯) _ _ _
      D.toCore
  let : InnerProductSpace Real (𝒯) :=
    @InnerProductSpace.ofCore Real (𝒯) _ _ _ D.toCore.toCore
  have hA : A.IsSymmetric := by
    intro y z
    rw [Metric.MetricFiberData.toCore_inner D (A y) z,
      Metric.MetricFiberData.toCore_inner D y (A z)]
    exact hs y z
  have hn : Module.finrank ℝ 𝒯 = n := finrank_euclideanSpace_fin
  let ob := hA.eigenvectorBasis hn
  let e : Module.Basis (Fin n) ℝ 𝒯 := ob.toBasis
  let ρ := hA.eigenvalues hn
  let B := (G.inner x).toBilinForm
  have he (i j : Fin n) : B (e i) (e j) = if i = j then 1 else 0 := by
    have hi : Inner.inner ℝ (ob i) (ob j) = D.inner (ob i) (ob j) :=
      Metric.MetricFiberData.toCore_inner D (ob i) (ob j)
    exact hi.symm.trans (ob.inner_eq_ite i j)
  have hp (i : Fin n) : B (e i) v = e.repr v i := by
    rw [proj B e (fun i j hij => by rw [he,ite_eq_right hij]),he,ite_eq_left rfl,mul_one]
  change 0 ≤ B (A v) v
  have heq := congrArg (fun y => B (A y) v) (e.sum_repr v)
  rw [← heq,map_sum,map_sum,LinearMap.sum_apply]
  apply Finset.sum_nonneg
  intro i _
  have hi : A (e i) = ρ i • e i := hA.apply_eigenvectorBasis hn i
  have hr := h (e i) (e.ne_zero i) (ρ i) hi
  rw [map_smul,hi,map_smul,map_smul]
  change 0 ≤ e.repr v i * (ρ i * B (e i) v)
  rw [hp]
  nlinarith only [mul_nonneg hr (sq_nonneg (e.repr v i))]

end CurvatureTrace

end Paper
end AncientKRF
end
