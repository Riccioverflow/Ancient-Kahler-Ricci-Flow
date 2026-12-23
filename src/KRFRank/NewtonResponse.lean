import KRFRank.NewtonFlux

/-! # Derivative of the squared gradient along a Newton field -/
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


def response (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (x : M) : ℝ :=
  g.inner x (gradG g f x) (flux g f k x)

theorem flux_deriv (g : SmoothRiemannianMetric I₁ M) (f : SF) (k : ℕ) (x : M) :
    mvfderiv I₁ (f : M → ℝ) x (flux g f k x) = response g f k x :=
  (inner_gradientFun g f x (flux g f k x)).symm

theorem transform_comm (g : SmoothRiemannianMetric I₁ M) (k : ℕ) (x : M) (v : V x) :
    shift g x (transform g k x v) = transform g k x (shift g x v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [transform_succ,transform_succ,map_sub,map_smul,ih]

omit [T2Space M] in
theorem gradSq_smooth (g : SmoothRiemannianMetric I₁ M) (f : SF) :
    ContMDiff I₁ 𝓘(ℝ,ℝ) ∞ (gradSq g f) :=
  Metric.contMDiff_metric_inner g (gradG g f) (gradG g f)

theorem square_deriv (hs : gradientRicciSoliton g f 1) (x : M) (v : V x) :
    mvfderiv I₁ (gradSq g f) x v = 2 * g.inner x (gradG g f x) (shift g x v) := by
  have hd := (gradG g f).contMDiff.mdifferentiable (by simp) x
  have hi := (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner v hd hd
  change mvfderiv I₁ (gradSq g f) x v = g.inner x (lc (gradG g f) x v) (gradG g f x) +
    g.inner x (gradG g f x) (lc (gradG g f) x v) at hi
  rw [hi,g.symm x (lc (gradG g f) x v),← two_mul,shift_gradient hs]
  rfl

theorem square_flux (hs : gradientRicciSoliton g f 1) (k : ℕ) (x : M) :
    mvfderiv I₁ (gradSq g f) x (flux g f k x) =
      2 * (coeff g x (k+1) * gradSq g f x - response g f (k+1) x) := by
  rw [square_deriv hs]
  change 2 * g.inner x (gradG g f x) (shift g x (transform g k x (gradG g f x))) =
    2 * (coeff g x (k+1) * g.inner x (gradG g f x) (gradG g f x) -
    g.inner x (gradG g f x) (transform g (k+1) x (gradG g f x)))
  rw [transform_comm,transform_succ,map_sub,map_smul,smul_eq_mul,sub_sub_cancel]

end AncientKRF.Soliton.Newton
end
