import KRFRank.NewtonBalance
import KRFRank.NewtonSpectrum

/-! # Integration by parts with the whole Newton sequence -/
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
variable {P : ℝ → ℝ} [CompactSpace M]


theorem smooth_deriv_iter (hP : ContDiff ℝ ∞ P) (i : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv i P) := by
  induction i with
  | zero => simpa only [iteratedDeriv_zero] using hP
  | succ i ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2

omit [CompleteSpace E] in
theorem term_integrable (hP : ContDiff ℝ ∞ P)
    (hz : ∀ y, gradFun g f y = 0 → P =ᶠ[𝓝 (f y)] 0) (k i : ℕ) :
    Integrable (term g f (iteratedDeriv i P) k) (μg g) := by
  have h₁ := smooth_deriv_iter hP i
  have h₂ : ∀ y, gradFun g f y = 0 → iteratedDeriv i P =ᶠ[𝓝 (f y)] 0 := by
    intro y hy
    have he : P =ᶠ[𝓝 (f y)] fun _ => 0 := hz y hy
    filter_upwards [he.iteratedDeriv i] with z hz'
    change iteratedDeriv i P z = 0
    rw [show iteratedDeriv i P z = iteratedDeriv i (fun _ => (0:ℝ)) z from hz']
    simp
  apply int_of_cont g
  exact (multiplier_smooth h₁ h₂ k).continuous.mul
    (Metric.contMDiff_metric_inner g (gradG g f) (flux g f k)).continuous

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem integral_term_zero (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) {m : ℕ} (hm : Rk = 2*m)
    (hP : ContDiff ℝ ∞ P) (hz : ∀ y, gradFun g f y = 0 → P =ᶠ[𝓝 (f y)] 0)
    (k i : ℕ) (hi : k+i = m) :
    (∫ x, term g f (iteratedDeriv i P) k x ∂μg g) = 0 := by
  induction i generalizing k with
  | zero =>
    have ht (x : M) : flux g f k x = 0 :=
      transform_top hk hb (m := k) (by omega) x (gradG g f x)
    simp [term,response,ht]
  | succ i ih =>
    have hc : RiemannianMetricComplete g := by constructor; infer_instance
    have h₁ := smooth_deriv_iter hP i
    have h₂ : ∀ y, gradFun g f y = 0 → iteratedDeriv i P =ᶠ[𝓝 (f y)] 0 := by
      intro y hy
      have he : P =ᶠ[𝓝 (f y)] fun _ => 0 := hz y hy
      filter_upwards [he.iteratedDeriv i] with z hz'
      change iteratedDeriv i P z = 0
      rw [show iteratedDeriv i P z = iteratedDeriv i (fun _ => (0:ℝ)) z from hz']
      simp
    have he := funext (div_testField hk hb hc hs h₁ h₂ k)
    rw [← iteratedDeriv_succ] at he
    have ha := Global.integral_divergence_eq_zero_of_compact g (testField h₁ h₂ k)
    rw [he,integral_add (term_integrable hP hz k (i+1))
      ((term_integrable hP hz (k+1) i).const_mul _),integral_const_mul,
      ih (k+1) (by omega),mul_zero,add_zero] at ha
    exact ha

end AncientKRF.Soliton.Newton
end
