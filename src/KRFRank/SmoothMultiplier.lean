import KRFRank.PowerField

/-! # Regularization of the Newton test vector fields -/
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


open MeasureTheory DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₁ M
variable {s ε a : ℝ} {B : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {P : ℝ → ℝ}

def smoothMultiplier (g : SmoothRiemannianMetric I₁ M) (f : SF) (hP : ContDiff ℝ ∞ P)
    (hε : 0 < ε) (k : ℕ) : SF :=
  ⟨fun x => P (f x) * (gradSq g f x + ε)⁻¹ ^ (k+1),fun x =>
    ((hP.contMDiff.comp f.contMDiff) x).mul
      (((((gradSq_smooth g f) x).add contMDiffAt_const).inv₀
        (add_pos_of_nonneg_of_pos (gradSq_nonneg g f x) hε).ne').pow (k+1))⟩

omit [CompleteSpace E] [T2Space M] in
theorem smooth_multiplier_deriv (hP : ContDiff ℝ ∞ P) (hε : 0 < ε)
    (k : ℕ) (v : V x) :
    mvfderiv I₁ (smoothMultiplier g f hP hε k : M → ℝ) x v =
      deriv P (f x) * mvfderiv I₁ (f : M → ℝ) x v * (gradSq g f x+ε)⁻¹ ^ (k+1) -
      ((k:ℝ)+1) * (gradSq g f x+ε)⁻¹ ^ (k+2) * P (f x) * mvfderiv I₁ (gradSq g f) x v := by
  have hp := hP.differentiable (by simp) (f x)
  have h₁ := f.contMDiff.mdifferentiable (by simp) x
  have h₂ := (gradSq_smooth g f).mdifferentiable (by simp) x
  have hd : HasDerivAt (fun t : ℝ => (t+ε)⁻¹ ^ (k+1))
      (-((k:ℝ)+1) * (gradSq g f x+ε)⁻¹ ^ (k+2)) (gradSq g f x) := by
    have ht := (inv_power_deriv k (add_pos_of_nonneg_of_pos (gradSq_nonneg g f x) hε).ne').comp
      (gradSq g f x) ((hasDerivAt_id' _).add_const ε)
    simpa only [Function.comp_def,mul_one] using ht
  have hm := Operator.mvfderiv_mul v (hp.mdifferentiableAt.comp x h₁)
      (hd.differentiableAt.mdifferentiableAt.comp x h₂)
  simp only [Function.comp_def] at hm
  change mvfderiv I₁ (fun y => P (f y) * (gradSq g f y+ε)⁻¹ ^ (k+1)) x v = _
  rw [hm,mvfderiv_comp_eq_deriv_mul x hp h₁,mvfderiv_comp_eq_deriv_mul x hd.differentiableAt h₂,
    hd.deriv]
  ring

def regularTerm (g : SmoothRiemannianMetric I₁ M) (f : SF) (P : ℝ → ℝ)
    (k : ℕ) (ε : ℝ) (x : M) : ℝ :=
  P (f x) * (gradSq g f x+ε)⁻¹ ^ (k+1) * response g f k x

def residue (g : SmoothRiemannianMetric I₁ M) (f : SF) (P : ℝ → ℝ)
    (k : ℕ) (ε : ℝ) (x : M) : ℝ :=
  ε * (P (f x) * (gradSq g f x+ε)⁻¹ ^ (k+1)) * coeff g x k

end AncientKRF.Soliton.Newton
end
