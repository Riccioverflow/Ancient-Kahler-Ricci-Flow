import FullKRF.PicRotationNull

/-! # Scalar curvature vanishes if a balanced null pair survives every rotation -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open Rigidity
namespace Jacobi
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
omit [SigmaCompactSpace M]

theorem rotate_ric (G : SmoothRiemannianMetric Iₙ M) (A : Endₓ) (a b : Tx) :
    HasDerivAt (fun r : ℝ => ricciTensor G x (rotate (r • A) a) b)
      (ricciTensor G x (A a) b) 0 := by
  let f := ((ricciTensor G x).flip b).toContinuousLinearMap
  exact f.hasFDerivAt.comp_hasDerivAt (0:ℝ) (rotate_vector A a)

theorem rotate_vanish {a : TangentSpace Iₙ x} (ha : a ≠ 0)
    (hz : ∀ z w : Tx, ∀ r : ℝ,
      ricciTensor G x (rotate (r • rotation G a z) a) w = 0) (z w : Tx) :
    ricciTensor G x z w = 0 := by
  have h₀ := hz z w 0
  rw [rotate_zero] at h₀
  have he := (rotate_ric G (rotation G a z) a w).unique
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall (hz z w)))
  change ricciTensor G x (G.inner x a a • z - G.inner x z a • a) w = 0 at he
  simp only [map_sub,map_smul,smul_apply,sub_apply,smul_eq_mul,h₀,mul_zero,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (G.pos _ _ ha).ne'

theorem Rotations.scalar_zero (hk : Rotations G x)
    (h : NullRows G x) (hu : Balanced G u v) (hz : sec G u v = 0) :
    metricScalarAt G x = 0 := by
  have he (a z w : Tx) (r : ℝ) :=
    hk.ric_null h ((hk a z r).balanced hu) (((hk a z r).null u v).mpr hz) w
  have h₀ (z w : Tx) : ricciTensor G x z w = 0 := by
    by_cases hv : v.1 = 0
    · have hv' : v.2 ≠ 0 := by
        intro hh
        have hh' := hu.second
        simp [mag,hv,hh] at hh'
      exact rotate_vanish hv' (fun p q r => (he _ p q r).2) z w
    exact rotate_vanish hv (fun p q r => (he _ p q r).1) z w
  obtain ⟨E,hE⟩ := exists_orthonormal_basis G x
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal G E hE]
  exact Finset.sum_eq_zero fun i _ => h₀ _ _

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
