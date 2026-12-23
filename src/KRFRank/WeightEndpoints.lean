import KRFRank.WeightRange

/-! # The largest and smallest weights occur at opposite ends of the potential -/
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

variable [SigmaCompactSpace M]

theorem weight_endpoints (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hf : ∃ x y, f x ≠ f y) :
    ∃ (p q : M) (a b : ℝ), 0 < a ∧ 0 < b ∧
      (∀ x, f p ≤ f x ∧ f x ≤ f q) ∧
      gradFun g f p = 0 ∧ gradFun g f q = 0 ∧
      (∃ u, g.inner p u u = 1 ∧ Weight g p u a) ∧
      (∃ v, g.inner q v v = 1 ∧ Weight g q v (-b)) ∧
      ∀ (y : M) (z : TangentSpace I₁ y) (c : ℝ), z ≠ 0 → Weight g y z c →
        -b ≤ c ∧ c ≤ a := by
  obtain ⟨⟨p,u,hu,hl⟩,⟨q,v,hv,hr⟩⟩ := ricci_range_ends hk hb
  let a := 1/2 - ricciTensor g p u u
  let b := ricciTensor g q v v - 1/2
  have ha : Weight g p u a := extreme_weight hu (Or.inl (hl p))
  have hq : Weight g q v (-b) := by
    unfold b
    rw [neg_sub]
    exact extreme_weight hv (Or.inr (hr q))
  have hc (y : M) (z : TangentSpace I₁ y) (c : ℝ) (hz : z ≠ 0) (hw : Weight g y z c) :
      -b ≤ c ∧ c ≤ a := by
    obtain ⟨w,hw',he⟩ := hw.unit_ricci hz
    unfold a b
    constructor <;> linarith only [hl y w hw',hr y w hw',he]
  have hp₀ : gradFun g f p = 0 := soliton_extreme_critical hk hs hb hu (Or.inl hl)
  have hq₀ : gradFun g f q = 0 := soliton_extreme_critical hk hs hb hv (Or.inr hr)
  have hp' := ricci_min_potential hk hb hs hu hl
  have hq' := ricci_max_potential hk hb hs hv hr
  refine ⟨p,q,a,b,?_,?_,fun y => ⟨hp' y,hq' y⟩,hp₀,hq₀,⟨u,hu,ha⟩,⟨v,hv,hq⟩,hc⟩
  · by_contra! he
    have hw : WeightSign g p (-1) := by
      intro z c hz hw
      rw [neg_one_mul,neg_nonneg]
      exact (hc p z c hz hw).2.trans he
    have hh (x : M) : f x = f p := by
      apply le_antisymm _ (hp' x)
      simpa only [neg_one_mul,neg_le_neg_iff] using hw.global_min hk hb hs (by norm_num) hp₀ x
    obtain ⟨x,y,hxy⟩ := hf
    exact hxy ((hh x).trans (hh y).symm)
  by_contra! he
  have hw : WeightSign g q 1 := by
    intro z c hz hw
    rw [one_mul]
    exact (neg_nonneg.mpr he).trans (hc q z c hz hw).1
  have hh (x : M) : f x = f q := by
    apply le_antisymm (hq' x)
    simpa only [one_mul] using hw.global_min hk hb hs one_ne_zero hq₀ x
  obtain ⟨x,y,hxy⟩ := hf
  exact hxy ((hh x).trans (hh y).symm)

end AncientKRF.Soliton
end
