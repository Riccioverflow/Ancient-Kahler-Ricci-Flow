import KRFRank.PowerField

/-! # Square-root decay after cancelling the vanishing order -/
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


theorem residue_scalar {D l k : ℕ} {U A b C ε : ℝ}
    (hU : 0 ≤ U) (hε : 0 < ε) (hC : 0 ≤ C) (he : k+1 = l+D)
    (h : |A*b| ≤ C * U^l) :
    |ε * (A * (U+ε)⁻¹ ^ (k+1)) * b| ≤
      Real.sqrt ε * (C * pole ((D:ℝ)-1/2) ε U) := by
  let t := U+ε
  have ht : 0 < t := add_pos_of_nonneg_of_pos hU hε
  have h₁ : |A*b| ≤ C * t^l := h.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hU (le_add_of_nonneg_right hε.le) _) hC)
  have h₂ : ε ≤ Real.sqrt ε * Real.sqrt t := by
    calc
      ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left hU)) (Real.sqrt_nonneg _)
  have h₃ : pole ((D:ℝ)-1/2) ε U = Real.sqrt t * (t⁻¹)^D := by
    change t^(-((D:ℝ)-1/2)) = _
    rw [show -((D:ℝ)-1/2) = 1/2 + -(D:ℝ) by ring,Real.rpow_add ht,
      Real.rpow_neg ht.le,Real.rpow_natCast,Real.sqrt_eq_rpow,inv_pow]
  rw [he,h₃,show ε * (A * (U+ε)⁻¹ ^ (l+D)) * b = ε * (A*b) * t⁻¹^(l+D) by
    unfold t; ring,abs_mul,abs_mul,
    abs_of_pos hε,abs_of_pos (pow_pos (inv_pos.mpr ht) _)]
  calc
    _ ≤ (Real.sqrt ε * Real.sqrt t) * (C * t^l) * t⁻¹^(l+D) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_add]
      simp only [inv_pow]
      have hne := ht.ne'
      field_simp

end AncientKRF.Soliton.Newton
end
