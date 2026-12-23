import KRFRank.TransverseField

/-! # Convergence of the critical divergence to the real Hessian rank -/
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


open Finset

theorem weight_convergence {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (h : ∀ i, |d i| < 1) :
    Tendsto (fun k : ℕ => ∑ i, (1 - (1-(d i)^2)^(2*k))) atTop
      (𝓝 ((Fintype.card ι : ℝ) - (univ.filter (fun i => d i = 0)).card)) := by
  have hd (i) : Tendsto (fun k : ℕ => 1 - (1-(d i)^2)^(2*k)) atTop
      (𝓝 ((1:ℝ) - if d i = 0 then 1 else 0)) := by
    by_cases hi : d i = 0
    · simp [hi]
    rw [ite_eq_right hi]
    apply tendsto_const_nhds.sub
    have hn := abs_lt.mp (h i)
    have hu : 1-(d i)^2 < 1 := sub_lt_self _ (sq_pos_of_ne_zero hi)
    have hl : 0 ≤ 1-(d i)^2 := by nlinarith [hn.1,hn.2]
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) (by nlinarith)
  have ht := tendsto_finsetSum univ fun i _ => hd i
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,mul_one] at ht
  exact ht

theorem transverse_limit (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hz : gradFun g f x = 0)
    (h : ∀ (v : V x) (a : ℝ), v ≠ 0 → Weight g x v a → |a| < 1) :
    Tendsto (fun k : ℕ => divergenceG g (transverse g f k) x) atTop
      (𝓝 ((Rk : ℝ) - Module.finrank ℝ (weightSpace g x 0))) := by
  obtain ⟨e,d,he,hd⟩ := weight_basis hk hb x
  have ht := weight_convergence (d := d) (fun i => h _ _ (e.ne_zero i) (hd i))
  rw [Fintype.card_fin,weight_count he hd] at ht
  exact ht.congr' (Eventually.of_forall fun k => (div_transverse hs hz hd k).symm)

end AncientKRF.Soliton.Newton
end
