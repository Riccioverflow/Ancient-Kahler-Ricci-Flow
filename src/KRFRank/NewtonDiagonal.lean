import KRFRank.NewtonCov
import KRFRank.NewtonSpectrum

/-! # First variation of the trace coefficients in an orthonormal eigenbasis -/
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


omit [T2Space M] [FiniteDimensional ℝ E] in
theorem orth_trace (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : V x →L[ℝ] V x) :
    LinearMap.trace ℝ (V x) A.toLinearMap = ∑ i, g.inner x (A (e i)) (e i) := by
  have ht := linearMap_trace_eq_sum_inv_inner_apply g x e _
    (metricInverseInBasis_identity_of_orthonormal g e he) A.toLinearMap
  simp [identityInvMetric,diagonalInvMetric] at ht
  exact ht

theorem normalized_derivative (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (A : EndF) (k : ℕ) (v : V x) :
    mvfderiv I₁ (normalizedTrace A k : M → ℝ) x v =
      (2*((k:ℝ)+1))⁻¹ * ∑ i, g.inner x (Dg A x v (e i)) (e i) := by
  have heq : (normalizedTrace A k : M → ℝ) =
      fun y => (2*((k:ℝ)+1))⁻¹ * trace A y := by
    funext y
    exact div_eq_inv_mul _ _
  rw [heq,mvfderiv_const_mul_apply _ _ ((trace A).contMDiff.mdifferentiable (by simp) x),
    cov_trace (g := g),orth_trace he]

theorem shift_dual {a : ℝ} (hw : Weight g x u a) (v : V x) :
    g.inner x (shift g x v) u = a * g.inner x v u := by
  change g.inner x ((1/2:ℝ) • v - ricciSharp g x v) u = _
  rw [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,inner_ricciSharp,
    ricciTensor_symm g x v u,← inner_ricciSharp_right,hw,map_smul,smul_eq_mul]
  ring

theorem transform_dual {a : ℝ} (hw : Weight g x u a) (v : V x) (k : ℕ) :
    g.inner x (transform g k x v) u = remove (coeff g x) a k * g.inner x v u := by
  induction k generalizing v with
  | zero => exact (one_mul _).symm
  | succ k ih =>
    rw [transform_succ,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,ih,shift_dual hw,
      remove_succ]
    ring

theorem differentiated_product {w : Fin Rk → ℝ}
    (hd : ∀ i, Weight g x (e i) (d i))
    (hw : ∀ i, g.inner x (Dg (shift g) x v (e i)) (e i) = w i) (k : ℕ)
    (hi : ∀ i, g.inner x (Dg (transform g k) x v (e i)) (e i) =
        diagonal (coeff g x) d w i k) (i : Fin Rk) :
    g.inner x (Dg (compose (transform g k) (shift g)) x v (e i)) (e i) =
      w i * remove (coeff g x) (d i) k + d i * diagonal (coeff g x) d w i k := by
  rw [cov_compose,shift_weight (hd i),map_smul,map_add,add_apply,map_smul,smul_apply,
    smul_eq_mul,hi,transform_dual (hd i),hw]
  ring

end AncientKRF.Soliton.Newton
end
