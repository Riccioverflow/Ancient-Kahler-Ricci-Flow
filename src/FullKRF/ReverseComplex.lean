import FullKRF.ComparisonTensors

/-! # The inverse complex structure error in the forward tangent frame -/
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

namespace PointedComparison

variable (C : PointedComparison G x H y ε)
local notation "V" => EuclideanSpace ℝ (Fin n)

omit [T2Space M] [T2Space N] in
theorem inverse_deriv (z : C.U) (v : V) :
    (show V from mfderiv (𝓡 n) (𝓡 n) C.φ.symm (C.φ z)
      (mfderiv (𝓡 n) (𝓡 n) C.φ z v)) = v := by
  have hd := mfderiv_comp_apply z (C.φ.symm.contMDiff.mdifferentiableAt (by simp))
    (C.φ.contMDiff.mdifferentiableAt (by simp)) v
  have he : C.φ.symm ∘ C.φ = id := funext C.φ.symm_apply_apply
  rw [he,mfderiv_id] at hd
  exact hd.symm

omit [T2Space M] [T2Space N] in
theorem inverse_complex (hk : C.Carries K L) (J : TangentJ (𝓡 n) M)
    (z : C.U) (v : V) :
    (show V from C.reverse.complexDiff L J (C.φ z) (mfderiv (𝓡 n) (𝓡 n) C.φ z v)) =
      (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z (J z.val v - K z.val v)) := by
  have hc : (show V from Descent.cross C.φ.symm (fun w => J w.val) (C.φ z)
      (mfderiv (𝓡 n) (𝓡 n) C.φ z v)) =
      (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z (J z.val v)) := by
    apply (C.φ.symm.mfderivToContinuousLinearEquiv (by simp) (C.φ z)).injective
    refine (Descent.cross_apply C.φ.symm (fun w => J w.val) (C.φ z)
      (mfderiv (𝓡 n) (𝓡 n) C.φ z v)).trans ?_
    refine Eq.trans ?_ (C.inverse_deriv z (J z.val v)).symm
    exact congrArg₂ (fun (w : C.U) (a : V) => (show V from J w.val a))
      (C.φ.symm_apply_apply z) (C.inverse_deriv z v)
  rw [map_sub]
  exact congrArg₂ (fun a b : V => a - b) hc (hk z v).symm

theorem inverse_square (ha : C.pulled = A.restrictOpen C.U) (hk : C.Carries K L)
    (hj : ∀ z : C.U, ∀ v : V, A.inner z.val (J z.val v - K z.val v) (J z.val v - K z.val v) ≤
      δ^2 * A.inner z.val v v)
    (w : C.V) (u : V) (hu : C.reverse.reference.inner w u u = 1) :
    C.reverse.reference.inner w (C.reverse.complexDiff L J w u) (C.reverse.complexDiff L J w u) ≤ δ^2 := by
  obtain ⟨z,rfl⟩ := C.φ.surjective w
  obtain ⟨v,hv⟩ := (C.φ.mfderivToContinuousLinearEquiv (by simp) z).surjective u
  have hu' : (show V from mfderiv (𝓡 n) (𝓡 n) C.φ z v) = u := hv
  clear hv
  subst u
  have h (a : V) : C.reverse.reference.inner (C.φ z)
      (mfderiv (𝓡 n) (𝓡 n) C.φ z a) (mfderiv (𝓡 n) (𝓡 n) C.φ z a) = A.inner z.val a a := by
    have h' : C.pulled.inner z a a = A.inner z.val a a := by rw [ha]; rfl
    rw [pulled,pullbackMetricCross_inner] at h'
    exact h'
  have hv' := (h v).symm.trans hu
  have hh := hj z v
  rw [hv',mul_one] at hh
  have hd := C.inverse_complex hk J z v
  exact le_trans (le_of_eq ((congrArg₂ (fun a b : V => C.reverse.reference.inner (C.φ z) a b)
    hd hd).trans (h _))) hh

end PointedComparison
end Paper
end AncientKRF
end
