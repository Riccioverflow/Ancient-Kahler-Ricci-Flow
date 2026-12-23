import KRFRank.NewtonDiagonal

/-! # The directional derivative of each complex elementary symmetric function -/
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


theorem transform_variation {w : Fin Rk → ℝ}
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight g x (e i) (d i))
    (hw : ∀ i, g.inner x (Dg (shift g) x v (e i)) (e i) = w i) (k : ℕ) :
    (∀ i, g.inner x (Dg (transform g k) x v (e i)) (e i) = diagonal (coeff g x) d w i k) ∧
      mvfderiv I₁ (normalizedTrace (compose (transform g k) (shift g)) k : M → ℝ) x v =
        variation (coeff g x) d w k := by
  have step (j : ℕ) (hj : ∀ i, g.inner x (Dg (transform g j) x v (e i)) (e i) =
      diagonal (coeff g x) d w i j) :
      mvfderiv I₁ (normalizedTrace (compose (transform g j) (shift g)) j : M → ℝ) x v =
        variation (coeff g x) d w j := by
    rw [normalized_derivative he]
    simp_rw [differentiated_product hd hw j hj]
    rw [variation_rule (trace_law hd),← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  suffices hh : ∀ i, g.inner x (Dg (transform g k) x v (e i)) (e i) =
      diagonal (coeff g x) d w i k from ⟨hh,step k hh⟩
  induction k with
  | zero =>
    intro i
    rw [transform,cov_identity]
    simp [diagonal]
  | succ k ih =>
    intro i
    rw [transform,cov_sub,sub_apply,cov_scalar,step k ih,map_sub,sub_apply,
      map_smul,smul_apply,smul_eq_mul,he,ite_eq_left rfl,mul_one,differentiated_product hd hw k ih,
      diagonal_step]
    ring

end AncientKRF.Soliton.Newton
end
