import KRFRank.PairNormalize
import KRFRank.PairTouchEstimate

/-! # Derivative control at the maxima of the concentrating tests -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


local notation "Vx" => TangentSpace I x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "W" => weight g x u v
local notation "A" => vec4 (I := I) u (J x u) v (J x v)
variable {f : C^∞⟮I,M;ℝ⟯} {K b ε t C r N : ℝ}

private theorem peak_divide {a q S z : ℝ} (hN : 1 ≤ N) (hz : 0 ≤ z)
    (hh : N^2*q^2 ≤ (S - 2*N*a)*z) : N*q^2 ≤ (|S|+2*|a|)*z := by
  have hn := zero_lt_one.trans_le hN
  have hs : S - 2*N*a ≤ N*(|S|+2*|a|) := by
    linarith only [le_abs_self S,mul_le_mul_of_nonneg_right hN (abs_nonneg S),
      mul_le_mul_of_nonneg_left (neg_le_abs a) hn.le]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh,mul_le_mul_of_nonneg_right hs hz]

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] {F : AncientFlow I M} {ρ : ℝ}

theorem peak_derivative (hk : F.Kahler J) (hb : F.HasBK J) (hr : r+ρ < 0)
    (ht : |t-r| < ρ) (hN : 1 ≤ N) (hu : weight (F.S.metric t) x u v = 1)
    (h₀ : 0 ≤ C) (hC : ∀ z y, |formAt B x z y| ≤ C*weight (F.S.metric t) x z y)
    (hd : (N^2)⁻¹ * slope (N^2) (b+N*(t-r)^2) (formAt B x u v - f x) ≤ 1)
    (hm : ∀ s ∈ Icc (r-ρ) (r+ρ), ∀ y : M, ∀ z w, weight (F.S.metric s) y z w = 1 →
      peak N b r s (bisec (paperRm (F.S.metric s) y) (J y) z w) (formAt B y z w - f y) ≤
      peak N b r t (bisec (paperRm (F.S.metric t) x) (J x) u v) (formAt B x u v - f x))
    (w : TangentSpace I x) :
    let g := F.S.metric t
    N * (pairDiff g B f x u v w)^2 ≤
      (|pairCost g B f C x u v| + 2*|t-r|)*g.inner x w w := by
  have hi : t ∈ Ioo (r-ρ) (r+ρ) := by
    rw [abs_lt] at ht
    exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have hn := hi.2.trans hr
  let P (s : ℝ) := pairObjective (F.S.metric s) J B f (N^2)⁻¹ (N^2) (b+N*(s-r)^2)
  have he (s) (hs : s ∈ Icc (r-ρ) (r+ρ)) (y : M) (z a : TangentSpace I y)
      (hw : 0 < weight (F.S.metric s) y z a) : P s y z a ≤ P t x u v := by
    unfold P
    rw [← normalized_objective (hk s (hs.2.trans hr.le)) B f _ _ _ hw,
      objective_at_unit J B f N b s r (normalPair_unit hw),objective_at_unit J B f N b t r hu]
    exact hm s hs y _ _ (normalPair_unit hw)
  have hK := pow_pos (zero_lt_one.trans_le hN) 2
  have h : PairTouch (F.S.metric t) J B f u v (N^2)⁻¹ (N^2) (b+N*(t-r)^2) :=
    ⟨hu,inv_pos.mpr hK,hK,he t (Ioo_subset_Icc_self hi)⟩
  have hp : IsLocalMax (fun s => P s x u v) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hi] with s hs
    exact he s (Ioo_subset_Icc_self hs) x u v (weight_pos_iff.mpr
      (weight_pos_iff.mp (zero_lt_one.trans_eq hu.symm)))
  have hd' : (N^2)⁻¹ * slope (N^2) (b+N*(t-r)^2 + f x) (formAt B x u v) ≤ 1 := by
    rw [slope,boost_shift _ _ _ (f x)]
    exact hd
  have hbk := (complexBK_iff ((hk t hn.le).identities x)).mp (hb t hn.le x)
  have hge : 0 ≤ (F.S.metric t).inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    exact ((F.S.metric t).pos x w hw).le
  exact peak_divide hN hge (h.estimate hn (hk t hn.le) hbk hp hd' h₀ hC w)


end AncientKRF.TwoPlanes
end
