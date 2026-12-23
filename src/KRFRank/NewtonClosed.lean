import KRFRank.NewtonRicci

/-! # Closedness of the Ricci form expressed in the covariant derivative of the Hessian -/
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


theorem cov_shift (x : M) (v u w : V x) :
    g.inner x (Dg (shift g) x v u) w = -dRic g x v u w := by
  have ha := (Dg).isCovariantDerivativeOnUniv.smul_const (1/2:ℝ)
    ((identity (E := E) (M := M)).contMDiff.mdifferentiable (by simp) x)
  have he : Dg ((1/2:ℝ) • identity : EndF) x v = (1/2:ℝ) • Dg identity x v := congr($ha v)
  change g.inner x (Dg ((1/2:ℝ) • identity - raised g : EndF) x v u) w = _
  rw [cov_sub,he,cov_identity,smul_zero,zero_sub,neg_apply,map_neg,neg_apply,cov_raised]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem cov_shift_closed (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (x : M) (u v : V x) :
    g.inner x (Dg (shift g) x u v) v =
      g.inner x (Dg (shift g) x v u) v + g.inner x (Dg (shift g) x (J x v) u) (J x v) := by
  rw [cov_shift,cov_shift,cov_shift,dRic_closed hk hc x u v,
    dRic_symmetric g x v v u,dRic_symmetric g x (J x v) (J x v) u,neg_add]

end AncientKRF.Soliton.Newton
end
