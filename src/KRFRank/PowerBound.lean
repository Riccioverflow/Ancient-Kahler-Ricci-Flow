import KRFRank.PoleEstimate
import KRFRank.PowerField

/-! # Uniform integrability estimate for a regularized inverse power -/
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

omit [CompleteSpace E] [T2Space M] in
theorem direction_cont (g : SmoothRiemannianMetric I₁ M) (B : SF) (X : VF) :
    Continuous (fun y => mvfderiv I₁ (B : M → ℝ) y (X y)) := by
  have he (y : M) : mvfderiv I₁ (B : M → ℝ) y (X y) =
      g.inner y (gradG g B y) (X y) := (inner_gradientFun g B y (X y)).symm
  simp only [he]
  exact (Metric.contMDiff_metric_inner g (gradG g B) X).continuous

variable [CompactSpace M] [SigmaCompactSpace M]

omit [CompleteSpace E] in
theorem power_bound (g : SmoothRiemannianMetric I₁ M)
    (hB : ∀ x : M, 0 ≤ B x) (X : VF) (hs : 0 ≤ s)
    (hz : ∀ x, B x = 0 → ∀ᶠ y in 𝓝 x, 2*s+1/2 ≤ divergenceG g X y ∧
      mvfderiv I₁ (B : M → ℝ) y (X y) ≤ 2*B y) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → (∫ x, pole s ε (B x) ∂μg g) ≤ C := by
  obtain ⟨C,_,hh⟩ := pole_estimate B.contMDiff.continuous
    (Local.divergence_g_contMDiff g X).continuous (direction_cont g B X) hB hs hz
  refine ⟨2*(∫ _x : M, C ∂μg g),fun ε hε => ?_⟩
  let Y := weighted (inversePower hB hε s) X
  have hi : Integrable (fun x => pole s ε (B x)) (μg g) :=
    int_of_cont g (inversePower hB hε s).contMDiff.continuous
  have hd := int_of_cont g (Local.divergence_g_contMDiff g Y).continuous
  have hc := int_of_cont g (continuous_const (y := C))
  have hm := integral_mono (hi.const_mul (1/2)) (hc.add hd) (fun x => by
    simp only [Pi.add_apply,Y,div_weighted,inversePower_deriv]
    change 1/2 * pole s ε (B x) ≤ C + (-s * (pole s ε (B x) / (B x + ε)) *
      mvfderiv I₁ (B : M → ℝ) x (X x) + pole s ε (B x) * divergenceG g X x)
    have hp := hh x ε hε
    unfold pole
    simp only [div_eq_mul_inv] at hp ⊢
    linarith only [hp])
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul,integral_add hc hd,Global.integral_divergence_eq_zero_of_compact g Y] at hm
  linarith only [hm]

end AncientKRF.Soliton.Newton
end
