import KRFRank.OppositeSpeeds

/-! # Equal extreme speeds and a two-sided bound for Ricci -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}

variable [NeZero (Module.finrank ℝ E)] [CompactSpace M] [ConnectedSpace M]

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Geometry.Metric.TensorInner

omit [ConnectedSpace M] [CompactSpace M] [CompleteSpace E] [T2Space M]
    [NeZero (Module.finrank ℝ E)] [FiniteDimensional ℝ E] in
theorem unit_nonzero {v : TangentSpace I₁ p} (hv : g.inner p v v = 1) : v ≠ 0 := by
  intro h
  rw [h,map_zero] at hv
  exact zero_ne_one hv

omit [ConnectedSpace M] [CompactSpace M] in
theorem unit_weight_lt_half (hk : IsKahler g J) (hb : StrictBK g J)
    {u : TangentSpace I₁ p} (hu : g.inner p u u = 1) (hw : Weight g p u a) : a < 1/2 := by
  have h := hk.ricci_trace p u
  have hh : 0 < 2 * ricciTensor g p u u := by
    rw [← h]
    exact Finset.sum_pos (fun i _ => hb p _ _ (unit_nonzero hu)
      ((smoothOrthoFrameBasis g p).ne_zero i)) Finset.univ_nonempty
  rw [← inner_ricciSharp,hw,map_smul,smul_apply,smul_eq_mul,hu,mul_one] at hh
  linarith only [hh]

variable [SigmaCompactSpace M]
theorem balanced_weights (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hf : ∃ x y, f x ≠ f y) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ WeightBound g r ∧
      ∃ p q : M, (∀ x, f p ≤ f x ∧ f x ≤ f q) ∧ gradFun g f p = 0 ∧ gradFun g f q = 0 ∧
        (∃ u, g.inner p u u = 1 ∧ Weight g p u r) ∧
        (∃ v, g.inner q v v = 1 ∧ Weight g q v (-r)) := by
  obtain ⟨p,q,a,b,ha,hb',hf',hp,hq,⟨u,hu,h₁⟩,⟨v,hv,h₂⟩,hB⟩ := weight_endpoints hk hb hs hf
  have hr : WeightBound g (max a b) := by
    intro y z c hz hw
    obtain ⟨hl,hu⟩ := hB y z c hz hw
    exact abs_le.mpr ⟨(neg_le_neg (le_max_right _ _)).trans hl,hu.trans (le_max_left _ _)⟩
  have he : a = b := by
    rcases le_total a b with hl | hl
    · rw [max_eq_right hl] at hr
      obtain ⟨⟨x,_,_,_,w,hw,h⟩,_⟩ :=
        h₂.both_signs hk hb hs hb' hr hq hv ((abs_neg b).trans (abs_of_pos hb'))
      exact hl.antisymm (hB x w b (unit_nonzero hw) h).2
    rw [max_eq_left hl] at hr
    obtain ⟨_,y,_,_,_,w,hw,h⟩ := h₁.both_signs hk hb hs ha hr hp hu (abs_of_pos ha)
    exact (neg_le_neg_iff.mp (hB y w (-a) (unit_nonzero hw) h).1).antisymm hl
  subst b
  rw [max_self] at hr
  exact ⟨a,ha,unit_weight_lt_half hk hb hu h₁,hr,p,q,hf',hp,hq,⟨u,hu,h₁⟩,v,hv,h₂⟩

end AncientKRF.Soliton
end
