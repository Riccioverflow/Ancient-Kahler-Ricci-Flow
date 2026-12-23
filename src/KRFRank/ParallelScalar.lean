import KRFRank.IrreducibleSlice
import KRFFields.Local

/-! # Scalar curvature of a parallel or Einstein metric -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]
  {J : TangentJ (𝓡 n) M}


open TwoPlanes
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}


open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
open DifferentialGeometry.Geometry.Connection.MetricTrace

theorem Symmetry.ParallelCurvature.scalar_constant [ConnectedSpace M]
    (h : Symmetry.ParallelCurvature g) (x y : M) :
    metricScalarAt g x = metricScalarAt g y := by
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  have hd : MDifferentiable I₁ 𝓘(ℝ,ℝ) (metricScalarAt g) :=
    (metricScalar_smooth g).mdifferentiable (by simp)
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := metricScalarAt g)
    (isLocallyConstant_of_mfderiv_eq_zero hd ?_) x y
  intro p
  apply ContinuousLinearMap.ext
  intro v
  change mvfderiv (I := I₁) (metricScalarAt g) p v = 0
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g p
  have hi := metricInverseInBasis_of_orthonormal g b hb
  have hs := Curvature.Metric.scalar_curvature_differential_eq_ricci_trace g b _ hi v
  simp [identityInvMetric,diagonalInvMetric,ite_mul] at hs
  refine hs.trans ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  change dRic g p v (b i) (b i) = 0
  rw [dRic_frame b hb]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [dRm,h,zero_apply]

theorem TwoPlanes.Einstein.scalar_value {c : ℝ} (h : Einstein g c) (x : M) :
    metricScalarAt g x = (n:ℝ)*c := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  have hn : Module.finrank ℝ (TangentSpace I₁ x) = n := finrank_euclideanSpace_fin
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal g b hb]
  simp [h x,hb,hn]

theorem TwoPlanes.Einstein.positive [NeZero n] [Nonempty M]
    {c : ℝ} (h : Einstein g c) (hp : ∀ x v, v ≠ 0 → 0 < ricciTensor g x v v) : 0 < c := by
  let x := Classical.arbitrary M
  obtain ⟨b,hb⟩ := exists_orthonormal_basis g x
  let : NeZero (Module.finrank ℝ (TangentSpace I₁ x)) :=
    ⟨by change Module.finrank ℝ En ≠ 0
        rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have he : g.inner x (b 0) (b 0) = 1 := by simp [hb]
  have h₀ := hp x (b 0) (by intro hz; simp [hz] at he)
  rwa [h x,he,mul_one] at h₀

end AncientKRF
end
