import KRFRank.CriticalReturn

/-! # Critical levels on a nonconstant component of the fastest return -/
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


theorem nonconstant_level_return (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : StrictBK g J)
    (hx : x ∈ fixedComponent (action hk f t) p) (hg : gradFun g f x = 0)
    (hn : ∃ q ∈ fixedComponent (action hk f t) p, f q ≠ f x) :
    ∃ z ∈ fixedComponent (action hk f t) p, gradFun g f z = 0 ∧ f z = f x ∧
      ∃ (v : TangentSpace I₁ z) (a : ℝ), g.inner z v v = 1 ∧
        Weight g z v a ∧ a ≠ 0 ∧ Real.cos (a*t) = 1 := by
  let C := fixedComponent (action hk f t) p
  by_contra! h
  let P (y : M) := gradFun g f y = 0 ∧ f y = f x
  have hh (z : M) (hz : z ∈ C) : ∀ᶠ y in 𝓝 z, y ∈ C → (P z ↔ P y) := by
    by_cases hp : P z
    · have hh' := fixed_locally_constant hc hk hs hb hp.1 (h z hz hp.1 hp.2)
      filter_upwards [hh',eventually_eventually_nhds.mpr hh'] with y hy hy' hyc
      have hyz := hy (fixed_apply hyc)
      exact iff_of_true hp ⟨fixed_flat_critical hc hs hyc (hy'.mono fun w hw hwc =>
        (hw (fixed_apply hwc)).trans hyz.symm),hyz.trans hp.2⟩
    have hc' : IsClosed {y | P y} := (critical_compact hk f).isClosed.inter
      (isClosed_eq f.contMDiff.continuous continuous_const)
    filter_upwards [hc'.isOpen_compl.mem_nhds (show z ∈ {y | P y}ᶜ from hp)] with y hy _
    exact iff_of_false hp hy
  obtain ⟨q,hq,hq'⟩ := hn
  exact hq' (propagate_prop (P := P) isPreconnected_connectedComponentIn hh hx hq ⟨hg,rfl⟩).2

variable [SigmaCompactSpace M]

theorem WeightBound.two_levels (hm : WeightBound g r)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hb : StrictBK g J) (hr : 0 < r)
    (hx : x ∈ fixedComponent (action hk f (2*Real.pi/r)) p) (hg : gradFun g f x = 0)
    (hn : ∃ q ∈ fixedComponent (action hk f (2*Real.pi/r)) p, f q ≠ f x) :
    (∀ y, f x ≤ f y) ∨ (∀ y, f y ≤ f x) := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  obtain ⟨z,_,_,hz,v,a,hv,hw,ha,ht⟩ := nonconstant_level_return hc hk hs hb hx hg hn
  have he := le_antisymm (hm _ _ _ (unit_nonzero hv) hw) (speed_bound hr ha ht)
  rw [← hz]
  rcases (abs_eq hr.le).mp he with he|he <;> subst a
  · exact Or.inl (hm.bottom hk hb hs hv hw)
  exact Or.inr (hm.top hk hb hs hv hw)

end AncientKRF.Soliton
end
