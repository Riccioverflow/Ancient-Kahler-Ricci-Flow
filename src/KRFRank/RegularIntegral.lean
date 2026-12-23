import KRFRank.RegularBalance

/-! # Integration by parts with the regularized Newton terms -/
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

variable [CompactSpace M]

omit [CompleteSpace E] in
theorem regular_integrable (hP : ContDiff ℝ ∞ P) (hε : 0 < ε) (k : ℕ) :
    Integrable (regularTerm g f P k ε) (μg g) :=
  int_of_cont g ((smoothMultiplier g f hP hε k).contMDiff.continuous.mul
    (Metric.contMDiff_metric_inner g (gradG g f) (flux g f k)).continuous)

omit [CompleteSpace E] [CompactSpace M] in
theorem coeff_cont (g : SmoothRiemannianMetric I₁ M) (k : ℕ) :
    Continuous (fun x => coeff g x k) := by
  cases k with
  | zero => exact continuous_const
  | succ j => exact (normalizedTrace (compose (transform g j) (shift g)) j).contMDiff.continuous

omit [CompleteSpace E] in
theorem residue_integrable (hP : ContDiff ℝ ∞ P) (hε : 0 < ε) (k : ℕ) :
    Integrable (residue g f P k ε) (μg g) :=
  int_of_cont g (((continuous_const (y := ε)).mul
    (smoothMultiplier g f hP hε k).contMDiff.continuous).mul (coeff_cont g k))

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem regular_integral (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hP : ContDiff ℝ ∞ P) (hε : 0 < ε) (k : ℕ) :
    (∫ x, regularTerm g f (deriv P) k ε x ∂μg g) = -(2*((k:ℝ)+1)) *
      ((∫ x, regularTerm g f P (k+1) ε x ∂μg g) +
       (∫ x, residue g f P (k+1) ε x ∂μg g)) := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  have he := funext (regular_balance hk hb hc hs hP hε k)
  have ha := Global.integral_divergence_eq_zero_of_compact g
    (weighted (smoothMultiplier g f hP hε k) (flux g f k))
  have h₁ := regular_integrable (g := g) (f := f) hP hε (k+1)
  have h₂ := residue_integrable (g := g) (f := f) hP hε (k+1)
  have h₃ : Integrable (fun x => regularTerm g f P (k+1) ε x + residue g f P (k+1) ε x)
      (μg g) := h₁.add h₂
  rw [he,integral_add (regular_integrable (f := f) (contDiff_infty_iff_deriv.mp hP).2 hε k)
    (h₃.const_mul _),integral_const_mul,integral_add h₁ h₂] at ha
  linarith only [ha]

end AncientKRF.Soliton.Newton
end
