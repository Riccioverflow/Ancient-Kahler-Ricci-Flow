import KRFRank.NewtonResponse
import DifferentialGeometry.Geometry.Operator.HessianComposition

/-! # Smooth Newton multipliers supported away from the critical values -/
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
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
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

variable {P : ℝ → ℝ}

def multiplier (g : SmoothRiemannianMetric I₁ M) (f : SF) (P : ℝ → ℝ) (k : ℕ) (x : M) : ℝ :=
  P (f x) * (gradSq g f x)⁻¹ ^ (k+1)

theorem multiplier_smooth (hP : ContDiff ℝ ∞ P)
    (hz : ∀ y, gradFun g f y = 0 → P =ᶠ[𝓝 (f y)] 0) (k : ℕ) :
    ContMDiff I₁ 𝓘(ℝ,ℝ) ∞ (multiplier g f P k) := by
  intro x
  by_cases h : gradFun g f x = 0
  · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(f.contMDiff.continuous.continuousAt (x := x)).eventually (hz x h)] with y hy
    change P (f y) = 0 at hy
    rw [multiplier,hy,zero_mul]
  have hg : gradSq g f x ≠ 0 := (g.pos x (gradFun g f x) h).ne'
  exact ((hP.contMDiff.comp f.contMDiff) x).mul
    ((((gradSq_smooth g f) x).inv₀ hg).pow (k+1))


theorem inv_power_deriv (k : ℕ) {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun t : ℝ => t⁻¹ ^ (k+1)) (-((k:ℝ)+1) * a⁻¹ ^ (k+2)) a := by
  have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-a⁻¹ ^ 2) a := by
    refine ((hasDerivAt_id' a).inv ha).congr_deriv ?_
    rw [neg_div,one_div,inv_pow]
  refine (hi.pow (k+1)).congr_deriv ?_
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_add]
  ring

theorem multiplier_deriv (hP : ContDiff ℝ ∞ P) (k : ℕ) (v : V x) (hx : gradSq g f x ≠ 0) :
    mvfderiv I₁ (multiplier g f P k) x v =
      deriv P (f x) * mvfderiv I₁ (f : M → ℝ) x v * (gradSq g f x)⁻¹ ^ (k+1) -
      ((k:ℝ)+1) * (gradSq g f x)⁻¹ ^ (k+2) * P (f x) * mvfderiv I₁ (gradSq g f) x v := by
  have hp := hP.differentiable (by simp) (f x)
  have h₁ := f.contMDiff.mdifferentiable (by simp) x
  have h₂ := (gradSq_smooth g f).mdifferentiable (by simp) x
  have hd := inv_power_deriv k hx
  unfold multiplier
  have hm := Operator.mvfderiv_mul v (hp.mdifferentiableAt.comp x h₁)
      (hd.differentiableAt.mdifferentiableAt.comp x h₂)
  simp only [Function.comp_def] at hm
  rw [hm,mvfderiv_comp_eq_deriv_mul x hp h₁,mvfderiv_comp_eq_deriv_mul x hd.differentiableAt h₂,
    hd.deriv]
  ring

end AncientKRF.Soliton.Newton
end
