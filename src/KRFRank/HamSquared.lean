import KRFRank.SquareProjection
import KRFRank.HamTransform

/-! # The transverse Hessian of the squared gradient without the soliton equation -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯

variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ,E) x)}
  {d : Fin (Module.finrank ℝ E) → ℝ}

open HomBundle HomBundle.General
local notation "lc" => leviCivitaConnection g
local notation "Dg" => homBundleCovariantDerivativeGen I₁ M E V E V lc lc
variable {u v w : TangentSpace 𝓘(ℝ,E) x}



open EntropyRigidity

theorem ham_field_critical 
    (hz : gradFun g f x = 0) (A : EndF) (v : V x) :
    lc (fieldOnGrad g f A) x v = A x (hess g f x v) := by
  have hi : Dg A x v (gradG g f x) =
      lc (fieldOnGrad g f A) x v - A x (lc (gradG g f) x v) :=
    homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc A (gradG g f) x v
  have hz' : gradG g f x = 0 := hz
  rw [hz',map_zero] at hi
  exact sub_eq_zero.mp hi.symm

theorem ham_square_field  :
    gradG g (Newton.gradNormSq g f) = fieldOnGrad g f ((2:ℝ) • hess g f) := by
  ext x
  apply inner_ext_at g x
  intro v
  change g.inner x (gradientFun g (gradSq g f) x) v =
    g.inner x ((2:ℝ) • hess g f x (gradG g f x)) v
  rw [inner_gradientFun,gradSq_deriv,map_smul,smul_apply,smul_eq_mul,symmetric]

theorem ham_square_hess 
    (hz : gradFun g f x = 0) (v : V x) :
    hessFun g (Newton.gradNormSq g f) x v v = 2 * g.inner x (hess g f x v) (hess g f x v) := by
  rw [hessFun_eq_cov_grad g (Newton.gradNormSq g f).contMDiff]
  change g.inner x (lc (gradG g (Newton.gradNormSq g f)) x v) v = _
  rw [ham_square_field,ham_field_critical hz]
  change g.inner x ((2:ℝ) • hess g f x (hess g f x v)) v = _
  rw [map_smul,smul_apply,smul_eq_mul,symmetric]


theorem ham_square_zero (hp : gradFun g f x = 0) :
    Newton.gradNormSq g f x = 0 ∧ gradFun g (Newton.gradNormSq g f) x = 0 := by
  constructor
  · change g.inner x (gradFun g f x) (gradFun g f x) = 0
    rw [hp,map_zero]
  change gradG g (Newton.gradNormSq g f) x = 0
  rw [ham_square_field]
  change ((2:ℝ) • hess g f) x (gradFun g f x) = 0
  rw [hp,map_zero]


end AncientKRF.Soliton.Hamiltonian
end
