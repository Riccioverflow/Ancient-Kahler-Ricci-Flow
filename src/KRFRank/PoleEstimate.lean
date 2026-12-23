import KRFRank.LocalBound

/-! # Uniform bound on the difference between the pole and its divergence term -/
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


theorem pole_estimate {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {B D L : Z → ℝ} (hc : Continuous B) (hD : Continuous D) (hL : Continuous L)
    (hB : ∀ x, 0 ≤ B x) {s : ℝ} (hs : 0 ≤ s)
    (hz : ∀ x, B x = 0 → ∀ᶠ y in 𝓝 x, 2*s+1/2 ≤ D y ∧ L y ≤ 2*B y) :
    ∃ C > (0:ℝ), ∀ x (ε : ℝ), 0 < ε →
      (B x+ε)^(-s) * (1/2-D x+s*(L x/(B x+ε))) ≤ C := by
  apply compact_local_upper
  intro x
  rcases (hB x).eq_or_lt with he|hp
  · refine ⟨0,(hz x he.symm).mono fun y hy ε hε => ?_⟩
    have hb := add_pos_of_nonneg_of_pos (hB y) hε
    have hh : L y / (B y + ε) ≤ 2 := (div_le_iff₀ hb).mpr (by linarith only [hy.2,hε])
    apply mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hb.le _)
    linarith only [hy.1,mul_le_mul_of_nonneg_left hh hs]
  let b := B x/2
  have hb : 0 < b := half_pos hp
  let K := 1/2 - (D x-1) + s*((|L x|+1)/b)
  refine ⟨b^(-s) * max K 0,?_⟩
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (half_lt_self hp)),
    hD.continuousAt.eventually (lt_mem_nhds (sub_lt_self (D x) one_pos)),
    hL.continuousAt.eventually (gt_mem_nhds
      ((le_abs_self (L x)).trans_lt (lt_add_of_pos_right _ one_pos)))] with y hy hd hl
  intro ε hε
  have hu : b ≤ B y + ε := hy.le.trans (le_add_of_nonneg_right hε.le)
  have hi := div_le_div₀ (show 0 ≤ |L x| + 1 by positivity) hl.le hb hu
  have hk : 1/2 - D y + s*(L y/(B y+ε)) ≤ K := by
    unfold K
    linarith only [hd,mul_le_mul_of_nonneg_left hi hs]
  have ht := mul_le_mul_of_nonneg_left (hk.trans (le_max_left _ (0:ℝ)))
    (Real.rpow_nonneg (hb.le.trans hu) (-s))
  exact ht.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hb hu (neg_nonpos.mpr hs)) (le_max_right _ _))

end AncientKRF.Soliton.Newton
end
