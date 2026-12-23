import KRFRank.BalancedWeights

/-! # Ricci pinching by the fastest rotation and equality in the bounds -/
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


variable {r : ℝ}

theorem WeightBound.estimate (hr : WeightBound g r) (hk : IsKahler g J) (hb : StrictBK g J)
    (x : M) (v : TangentSpace I₁ x) (hv : g.inner x v v = 1) :
    1/2 - r ≤ ricciTensor g x v v ∧ ricciTensor g x v v ≤ 1/2 + r := by
  obtain ⟨⟨p,u,hu,hl⟩,⟨q,w,hw,hq⟩⟩ := ricci_range_ends hk hb
  have h₁ := (abs_le.mp (hr p u _ (unit_nonzero hu) (extreme_weight hu (Or.inl (hl p))))).2
  have h₂ := (abs_le.mp (hr q w _ (unit_nonzero hw) (extreme_weight hw (Or.inr (hq q))))).1
  exact ⟨(sub_le_comm.mp h₁).trans (hl x v hv),(hq x v hv).trans (by linarith only [h₂])⟩

variable [SigmaCompactSpace M]
theorem WeightBound.bottom (hr : WeightBound g r) (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) {u : TangentSpace I₁ p}
    (hu : g.inner p u u = 1) (hw : Weight g p u r) (x : M) : f p ≤ f x := by
  apply ricci_min_potential hk hb hs hu _ x
  intro y v hv
  rw [← inner_ricciSharp,hw,map_smul,smul_apply,smul_eq_mul,hu,mul_one]
  exact (hr.estimate hk hb y v hv).1

theorem WeightBound.top (hr : WeightBound g r) (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) {u : TangentSpace I₁ p}
    (hu : g.inner p u u = 1) (hw : Weight g p u (-r)) (x : M) : f x ≤ f p := by
  apply ricci_max_potential hk hb hs hu _ x
  intro y v hv
  rw [← inner_ricciSharp g p,hw,map_smul,smul_apply,smul_eq_mul,hu,mul_one,sub_neg_eq_add]
  exact (hr.estimate hk hb y v hv).2

theorem strict_ricci_bounds (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hf : ∃ x y, f x ≠ f y) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧
      (∀ y : M, ∀ v, g.inner y v v = 1 →
        1/2 - r ≤ ricciTensor g y v v ∧ ricciTensor g y v v ≤ 1/2 + r) ∧
      ∃ (p q : M) (u : TangentSpace I₁ p) (v : TangentSpace I₁ q),
        g.inner p u u = 1 ∧ g.inner q v v = 1 ∧
        ricciTensor g p u u = 1/2 - r ∧ ricciTensor g q v v = 1/2 + r ∧
        f p < f q ∧ (∀ x, f p ≤ f x ∧ f x ≤ f q) ∧
        q ∈ fixedComponent (action hk f (2*Real.pi/r)) p := by
  obtain ⟨r,hr,hr',ha,p,_,_,hp,_,⟨u,hu,hw⟩,_⟩ := balanced_weights hk hb hs hf
  obtain ⟨_,q,hq,_,_,v,hv,hv'⟩ := hw.both_signs hk hb hs hr ha hp hu (abs_of_pos hr)
  have h₁ := ha.bottom hk hb hs hu hw
  have h₂ := ha.top hk hb hs hv hv'
  refine ⟨r,hr,hr',ha.estimate hk hb,p,q,u,v,hu,hv,?_,?_,?_,fun x => ⟨h₁ x,h₂ x⟩,hq⟩
  · rw [← inner_ricciSharp,hw,map_smul,smul_apply,smul_eq_mul,hu,mul_one]
  · rw [← inner_ricciSharp,hv',map_smul,smul_apply,smul_eq_mul,hv,mul_one,sub_neg_eq_add]
  by_contra! he
  obtain ⟨x,y,hxy⟩ := hf
  exact hxy (le_antisymm ((h₂ x).trans (he.trans (h₁ y))) ((h₂ y).trans (he.trans (h₁ x))))

end AncientKRF.Soliton
end
