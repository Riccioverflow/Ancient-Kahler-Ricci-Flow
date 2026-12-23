import KRFRank.TransverseField

/-! # Logarithmic derivative bound along the transverse field -/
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


theorem approx_bound (hk : IsKahler g J) (hb : StrictBK g J) (x : M) (v : V x) (k : ℕ) :
    g.inner x v (shift g x (approxInverse g (2*k) x v)) ≤ g.inner x v v := by
  obtain ⟨e,d,he,hd⟩ := weight_basis hk hb x
  rw [approx_commute]
  conv_lhs => arg 2; rw [← orth_coordinates e he v]
  conv_rhs => arg 2; rw [← orth_coordinates e he v]
  simp only [map_sum,map_smul,approx_action (hd _),smul_eq_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [g.symm x v (e i)]
  have hp : 0 ≤ (1-(d i)^2)^(2*k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  linarith only [mul_nonneg hp (sq_nonneg (g.inner x (e i) v))]

theorem transverse_estimate (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (x : M) (k : ℕ) :
    mvfderiv I₁ (gradSq g f) x (transverse g f k x) ≤ 2 * gradSq g f x := by
  rw [square_deriv hs]
  exact mul_le_mul_of_nonneg_left (approx_bound hk hb x (gradG g f x) k) two_pos.le

end AncientKRF.Soliton.Newton
end
