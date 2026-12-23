import KRFRank.NewtonIntegral

/-! # Divergence formula for a field multiplied by a regularized inverse power -/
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

def weighted (w : SF) (X : VF) : VF :=
  ⟨fun x => w x • X x,w.contMDiff.smul_section X.contMDiff⟩

omit [CompleteSpace E] in
theorem div_weighted (g : SmoothRiemannianMetric I₁ M) (w : SF) (X : VF) (x : M) :
    divergenceG g (weighted w X) x =
      mvfderiv I₁ (w : M → ℝ) x (X x) + w x * divergenceG g X x := by
  rw [← divergence_levi_eq]
  change divergence (leviCivitaConnection g) ((w : M → ℝ) • (fun y => X y)) x = _
  rw [divergence_smul _ inferInstance (w.contMDiff.mdifferentiable (by simp) x)
    (X.contMDiff.mdifferentiable (by simp) x),
    show divergence (leviCivitaConnection g) (fun y => X y) x = divergenceG g X x from divergence_levi_eq g X x]
  ring

def pole (s ε t : ℝ) := (t+ε)^(-s)

def inversePower (hB : ∀ x : M, 0 ≤ B x) (hε : 0 < ε) (s : ℝ) : SF :=
  ⟨fun x => pole s ε (B x),fun x => by
    have h : B x + ε ≠ 0 := (add_pos_of_nonneg_of_pos (hB x) hε).ne'
    have hc := (Real.contDiffAt_rpow_const_of_ne (p := -s) (n := ∞) h).contMDiffAt
    exact hc.comp x ((B.contMDiff x).add contMDiffAt_const)⟩

theorem pole_deriv (s : ℝ) {t : ℝ} (h : t+ε ≠ 0) :
    HasDerivAt (pole s ε) ((-s) * (pole s ε t / (t+ε))) t := by
  have hd := (Real.hasDerivAt_rpow_const (p := -s) (.inl h)).comp t
    ((hasDerivAt_id' t).add_const ε)
  unfold pole
  simpa only [Real.rpow_sub_one h,mul_one,Function.comp_def] using hd

omit [CompleteSpace E] [T2Space M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem inversePower_deriv (hB : ∀ x : M, 0 ≤ B x) (hε : 0 < ε) (s : ℝ) (v : V x) :
    mvfderiv I₁ (inversePower hB hε s : M → ℝ) x v =
      -s * (pole s ε (B x) / (B x+ε)) * mvfderiv I₁ (B : M → ℝ) x v := by
  have hd := pole_deriv s (add_pos_of_nonneg_of_pos (hB x) hε).ne'
  change mvfderiv I₁ (fun y => pole s ε (B y)) x v = _
  rw [mvfderiv_comp_eq_deriv_mul x hd.differentiableAt (B.contMDiff.mdifferentiable (by simp) x),
    hd.deriv]

end AncientKRF.Soliton.Newton
end
