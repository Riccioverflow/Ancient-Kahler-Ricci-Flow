import KRFRank.FixedHamiltonian
import KRFRank.NewtonFlux
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion

/-! # The Hessian endomorphism and its covariant skew derivative -/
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



def hess (g : SmoothRiemannianMetric I₁ M) (f : SF) : EndF :=
  ⟨leviCivitaConnection g (gradG g f),fun z =>
    leviCivitaConnection_homSection_contMDiffAt
      (trivializationAt E (TangentSpace I₁) z) (Module.finBasis ℝ E) g
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
      (Eventually.of_forall ((gradG g f).contMDiff.mdifferentiable (by decide)))
      ((gradG g f).contMDiff z)⟩

def Eigen (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (v : V x) (a : ℝ) :=
  hess g f x v = a • v

theorem inner_hess (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (u v : V x) :
    g.inner x (hess g f x u) v = hessFun g f x u v :=
  (hessFun_eq_cov_grad g f.contMDiff x u v).symm

theorem symmetric (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (u v : V x) :
    g.inner x (hess g f x u) v = g.inner x u (hess g f x v) := by
  rw [g.symm x u,inner_hess,inner_hess,hessFun_symm_of_boundaryless g f.contMDiff]

omit [T2Space M] in
theorem Eigen.rotate {a : ℝ} (hv : Eigen g f x v a) (hs : HolField g J (gradG g f)) :
    Eigen g f x (J x v) a := by
  change leviCivitaConnection g (gradG g f) x (J x v) = _
  erw [hs,hv,map_smul]

variable (g f)

theorem cov_hess_apply
    (Y : VF) (x : M) (v : V x) :
    Dg (hess g f) x v (Y x) = lc (covApply lc Y (gradG g f)) x v -
      hess g f x (lc Y x v) :=
  homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc (hess g f) Y x v

theorem hess_ricci_identity
    (x : M) (u v : V x) :
    Dg (hess g f) x u v - Dg (hess g f) x v u = riemannOp lc x u v (gradG g f x) := by
  obtain ⟨Y,rfl,hy⟩ := exists_section_with_value_and_covariantDerivative_zero lc x u
  obtain ⟨Z,rfl,hz⟩ := exists_section_with_value_and_covariantDerivative_zero lc x v
  have ht := torsion_free_apply (cov := lc) (x := x) (fun y => congrFun (leviCivitaConnection_torsion_eq_zero g) y)
    (Y.contMDiff.mdifferentiableAt (by decide)) (Z.contMDiff.mdifferentiableAt (by decide))
  rw [cov_hess_apply,cov_hess_apply,riemannOp_apply_smooth lc Y.contMDiff Z.contMDiff
    (gradG g f).contMDiff,riemannSec_def,← ht,hy,hz]
  simp

end AncientKRF.Soliton.Hamiltonian
end
