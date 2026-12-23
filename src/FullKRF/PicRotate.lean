import FullKRF.PicParallelNull
import FullKRF.RotationIsometry

/-! # Differentiating the action of plane rotations on curvature -/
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

open CurvatureTrace Rigidity
namespace Jacobi
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
omit [SigmaCompactSpace M]

def Rotations (G : SmoothRiemannianMetric Iₙ M) (x : M) : Prop :=
  ∀ a b : TangentSpace Iₙ x, ∀ r : ℝ, PreservesZero G (x := x) (y := x)
    (rotate (r • rotation G a b))

section
open NormedSpace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem rotate_zero (A : Module.End ℝ V) (v : V) :
    rotate ((0:ℝ) • A) v = v := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  change exp (LinearMap.toContinuousLinearMap ((0:ℝ) • A)) v = v
  rw [zero_smul,map_zero,exp_zero]
  rfl

theorem rotate_vector (A : Module.End ℝ V) (v : V) :
    HasDerivAt (fun r : ℝ => rotate (r • A) v) (A v) 0 := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let L := LinearMap.toContinuousLinearMap A
  have h := (hasDerivAt_exp_smul_const' L 0).clm_apply (hasDerivAt_const 0 v)
  change HasDerivAt (fun r : ℝ => exp (LinearMap.toContinuousLinearMap (r • A)) v) _ _
  simp only [map_smul]
  simpa only [map_zero,add_zero,zero_add,zero_smul,exp_zero,one_apply_eq_self,
    mul_apply_eq_comp] using! h

theorem rotate_bilinear (A : Module.End ℝ V) (B : LinearMap.BilinForm ℝ V) (a b : V) :
    HasDerivAt (fun r : ℝ => B (rotate (r • A) a) (rotate (r • A) b))
      (B (A a) b + B a (A b)) 0 := by
  have h := B.toContinuousBilinearMap.hasDerivAt_of_bilinear
    (fun _ => rotate_vector A a) (fun _ => rotate_vector A b)
  rw [add_comm]
  simpa only [rotate_zero] using! h
end

def slot (G : SmoothRiemannianMetric Iₙ M) (w y : Tx) : LinearMap.BilinForm ℝ Tx :=
  -LinearMap.comp (G.inner x).toBilinForm (operator G x w y)

theorem slot_eval (G : SmoothRiemannianMetric Iₙ M) (w y a b : Tx) :
    slot G w y a b = paperRm G x a b w y := by
  rw [(Eternal.algebraic G x).pair_swap,paperRm,eq_inner_riem,G.symm]
  rfl
end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
