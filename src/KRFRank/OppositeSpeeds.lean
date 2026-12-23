import KRFRank.ReturningWeight
import KRFRank.WeightEndpoints

/-! # Both signs of an extreme speed occur on the same fixed component -/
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

variable {hk : IsKahler g J} {t : ℝ} {x : M} {r : ℝ}


def WeightBound (g : SmoothRiemannianMetric I₁ M) (r : ℝ) : Prop :=
  ∀ (x : M) (u : TangentSpace I₁ x) (a : ℝ), u ≠ 0 → Weight g x u a → |a| ≤ r

theorem Weight.both_signs (hk : IsKahler g J) (hb : StrictBK g J)
    (hs : gradientRicciSoliton g f 1) (hr : 0 < r) (hm : WeightBound g r)
    (hp : gradFun g f p = 0) {u : TangentSpace I₁ p} (hu : g.inner p u u = 1)
    (hw : Weight g p u a) (ha : |a| = r) :
    let C := fixedComponent (action hk f (2*Real.pi/r)) p
    (∃ x ∈ C, gradFun g f x = 0 ∧ IsMinOn (f : M → ℝ) C x ∧
      ∃ v, g.inner x v v = 1 ∧ Weight g x v r) ∧
    (∃ y ∈ C, gradFun g f y = 0 ∧ IsMaxOn (f : M → ℝ) C y ∧
      ∃ w, g.inner y w w = 1 ∧ Weight g y w (-r)) := by
  let C := fixedComponent (action hk f (2*Real.pi/r)) p
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  have he := action_fixed hk hp (2*Real.pi/r)
  have hne : (∃ q ∈ C, f p < f q) ∨ (∃ q ∈ C, f q < f p) := by
    by_contra! hh
    have h := hw.return_sign hu hc hs hp hr ha (fixed_mem he)
    have h₁ := h.1 (fun z hz => hh.2 z hz)
    have h₂ := h.2 (fun z hz => hh.1 z hz)
    linarith only [hr,h₁,h₂]
  have hx (z : M) (v : TangentSpace I₁ z) (b : ℝ) (hv : g.inner z v v = 1)
      (h₁ : Weight g z v b) (h₂ : b ≠ 0) (h₃ : Real.cos (b*(2*Real.pi/r)) = 1) : |b| = r := by
    have hv' : v ≠ 0 := by
      intro h
      rw [h,map_zero] at hv
      exact zero_ne_one hv
    exact le_antisymm (hm _ _ _ hv' h₁) (speed_bound hr h₂ h₃)
  constructor
  · obtain ⟨x,hx',hg,hl,v,b,hv,h₁,h₂,h₃⟩ :=
      returning_at_max hc hk hs hb he hne (-1) (by norm_num)
    have hl' : IsMinOn (f : M → ℝ) C x := by
      intro z hz
      change f x ≤ f z
      simpa only [neg_one_mul,neg_le_neg_iff] using (show -1 * f z ≤ -1 * f x from hl hz)
    have h := (h₁.return_sign hv hc hs hg hr (hx x v b hv h₁ h₂ h₃) hx').1 hl'
    exact ⟨x,hx',hg,hl',v,hv,h ▸ h₁⟩
  obtain ⟨y,hy,hg,hl,w,b,hw,h₁,h₂,h₃⟩ := returning_at_max hc hk hs hb he hne 1 one_ne_zero
  have hl' : IsMaxOn (f : M → ℝ) C y := by
    intro z hz
    change f z ≤ f y
    simpa only [one_mul] using (show 1 * f z ≤ 1 * f y from hl hz)
  have h := (h₁.return_sign hw hc hs hg hr (hx y w b hw h₁ h₂ h₃) hy).2 hl'
  exact ⟨y,hy,hg,hl',w,hw,h ▸ h₁⟩

end AncientKRF.Soliton
end
