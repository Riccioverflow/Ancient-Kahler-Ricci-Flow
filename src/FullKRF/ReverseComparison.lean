import FullKRF.ReverseComplex
import FullKRF.ComplexDistortion
import FullKRF.ComplexBounds

/-! # Definition 3.7 in the direction from the varying manifold to its model -/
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
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε r δ : ℝ}
    {J : TangentJ (𝓡 n) M} {L : TangentJ (𝓡 n) N}
    {A : SmoothRiemannianMetric (𝓡 n) M} {K : TangentJ (𝓡 n) M}
open TopologicalSpace DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace


open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.Coordinates
namespace PointedComparison
local notation "V" => EuclideanSpace ℝ (Fin n)

variable (C : PointedComparison G x H y ε)

theorem reverse_complex_error [NeZero n]
    (ha : C.pulled = A.restrictOpen C.U) (hk : C.Carries K L)
    (hj : ∀ z : C.U, ∀ v : V, A.inner z.val (J z.val v - K z.val v) (J z.val v - K z.val v) ≤
      δ^2 * A.inner z.val v v) (w : C.V) :
    C.reverse.complexSq L J w ≤ (n:ℝ)*δ^2 := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let d := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let T := smoothOrthoFrameBasis C.reverse.reference w
  have hon (i : Fin d) : C.reverse.reference.inner w (T i) (T i) = 1 := by
    unfold T
    rw [smoothOrthoFrameBasis_apply]
    simpa using smoothOrthoFrame_orthonormal_at_center C.reverse.reference w i i
  have h (i : Fin d) (_ : i ∈ Finset.univ) := C.inverse_square ha hk hj w (T i) (hon i)
  exact (Finset.sum_le_sum h).trans_eq (by simp [d])

theorem reverse_error [NeZero n] [SigmaCompactSpace M]
    (ha : C.pulled = A.restrictOpen C.U) (hk : C.Carries K L)
    (hclose : ∀ z : C.U, ∀ v : V, |A.inner z.val v v - G.inner z.val v v| ≤ 1/2 * G.inner z.val v v)
    (hj : ∀ z : C.U, ∀ v : V, Real.sqrt (G.inner z.val (K z.val v - J z.val v) (K z.val v - J z.val v)) ≤
      inverseTolerance n ε/2 * Real.sqrt (G.inner z.val v v))
    (h : ∀ z : C.U, ∀ i ≤ ⌊ε⁻¹⌋₊, metricDerivNorm i G A A z.val ≤ inverseTolerance n ε) (w : C.V) :
    C.reverse.complexSq L J w + C.reverse.errorSq w ≤ ε^2 := by
  exact (add_le_add (C.reverse_complex_error ha hk
    (fun z => complex_distortion _ (hclose z) (hj z)) w)
    (C.reverse_metric_error ha h w)).trans (inverseTolerance_le n ε)

end PointedComparison
end Paper
end AncientKRF
end
