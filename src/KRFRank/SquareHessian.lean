import KRFRank.NewtonResponse

/-! # The Hessian of the squared gradient at a critical point -/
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

namespace AncientKRF.Soliton.Newton
open TwoPlanes
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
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

open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open EntropyRigidity


def fieldOnGrad (g : SmoothRiemannianMetric I₁ M) (f : SF) (A : EndF) : VF :=
  ⟨fun x => A x (gradG g f x),A.contMDiff.clm_bundle_apply (gradG g f).contMDiff⟩

omit [CompleteSpace E] in
theorem fieldOnGrad_critical (hs : gradientRicciSoliton g f 1)
    (hz : gradFun g f x = 0) (A : EndF) (v : V x) :
    lc (fieldOnGrad g f A) x v = A x (shift g x v) := by
  have hi : Dg A x v (gradG g f x) =
      lc (fieldOnGrad g f A) x v - A x (lc (gradG g f) x v) :=
    homBundleCovariantDerivativeGen_apply I₁ M E V E V lc lc A (gradG g f) x v
  have hz' : gradG g f x = 0 := hz
  rw [hz',map_zero,shift_gradient hs] at hi
  exact sub_eq_zero.mp hi.symm

theorem shift_symm (g : SmoothRiemannianMetric I₁ M) (x : M) (v w : V x) :
    g.inner x (shift g x v) w = g.inner x v (shift g x w) := by
  change g.inner x ((1/2:ℝ) • v - ricciSharp g x v) w =
    g.inner x v ((1/2:ℝ) • w - ricciSharp g x w)
  rw [g.symm x v,map_sub,sub_apply,map_sub,sub_apply,
    map_smul,smul_apply,map_smul,smul_apply,inner_ricciSharp,inner_ricciSharp,
    g.symm x w,ricciTensor_symm g x v w]

def gradNormSq (g : SmoothRiemannianMetric I₁ M) (f : SF) : SF :=
  ⟨gradSq g f,gradSq_smooth g f⟩

theorem gradient_square_field (hs : gradientRicciSoliton g f 1) :
    gradG g (gradNormSq g f) = fieldOnGrad g f ((2:ℝ) • shift g) := by
  ext x
  apply inner_ext_at g x
  intro v
  change g.inner x (gradientFun g (gradSq g f) x) v =
    g.inner x ((2:ℝ) • shift g x (gradG g f x)) v
  rw [inner_gradientFun,square_deriv hs,map_smul,smul_apply,smul_eq_mul,shift_symm]

theorem square_hess_critical (hs : gradientRicciSoliton g f 1)
    (hz : gradFun g f x = 0) (v : V x) :
    hessFun g (gradNormSq g f) x v v = 2 * g.inner x (shift g x v) (shift g x v) := by
  rw [hessFun_eq_cov_grad g (gradNormSq g f).contMDiff]
  change g.inner x (lc (gradG g (gradNormSq g f)) x v) v = _
  rw [gradient_square_field hs,fieldOnGrad_critical hs hz]
  change g.inner x ((2:ℝ) • shift g x (shift g x v)) v = _
  rw [map_smul,smul_apply,smul_eq_mul,shift_symm]

end AncientKRF.Soliton.Newton
end
