import KRFRank.LeviEndpoint
import KRFRank.ClosestExistence

/-! # The strict Frankel dimension bound with penalties -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Exponential.Intrinsic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Frankel
open Sphere.Ray
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {g : SmoothRiemannianMetric I M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative


variable {c : ℝ → M} {L : ℝ} {V : ∀ t, TangentSpace I (c t)} {J : TangentJ I M}
  {hn : IsMetricNorm (I := I) (M := M) g} {A B : Set M}
local notation "vel" => fun t : ℝ => mfderiv Iᵣ I c t (1:ℝ)



variable {P Q : M → ℝ} {b : ℝ}

theorem Closest.sum_lt (h : Closest g A B c L) (hk : IsKahler g J)
    (hb : 0 < b) (hr : LowerBK g J b)
    (hm : IsLocalMin (logCost P Q) (c 0,c L)) (hp : Regular hn P) (hq : Regular hn Q)
    (U : Submodule ℝ (TangentSpace I (c 0))) (W : Submodule ℝ (TangentSpace I (c L)))
    (ha : ∀ u ∈ U, levi hn J P (c 0) u ≤ b/6 * g.inner (c 0) u u)
    (hd : ∀ w ∈ W, levi hn J Q (c L) w ≤ b/6 * g.inner (c L) w w) :
    Module.finrank ℝ U + Module.finrank ℝ W < Module.finrank ℝ E := by
  have hn' (x : M) (u : TangentSpace I x) : 0 ≤ g.inner x u u := by
    by_cases h : u = 0
    · simp [h]
    exact (g.pos _ _ h).le
  have hv (u) (hu : u ∈ U) (w) (hw : w ∈ W) (a : ℝ)
      (he : w = h.pmove u + (a*L) • vel L) : u = 0 ∧ w = 0 := by
    have ht := h.levi_bound hk hb hr hm hp hq u w a he
    have hh : g.inner (c 0) u u + g.inner (c L) w w ≤ 0 := by
      apply le_of_mul_le_mul_left _ hb
      linarith only [ht,ha u hu,hd w hw]
    constructor
    · by_contra hx
      linarith only [hh,g.pos _ _ hx,hn' _ w]
    by_contra hx
    linarith only [hh,g.pos _ _ hx,hn' _ u]
  let D := U.map h.pmove.toLinearMap
  have he : Module.finrank ℝ U = Module.finrank ℝ D := (h.pmove.submoduleMap U).finrank_eq
  have hz : D ⊓ W = ⊥ := by
    apply eq_bot_iff.mpr
    rintro w ⟨hw,hw'⟩
    obtain ⟨v,hv',rfl⟩ := Submodule.mem_map.mp hw
    exact (hv _ hv' _ hw' 0 (by simp)).2
  have hlt : D ⊔ W ≠ ⊤ := by
    intro htop
    have hm' : vel L ∈ D ⊔ W := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hm'
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hx
    change h.pmove u + y = _ at hxy
    obtain ⟨h₁,h₂⟩ := hv _ hu _ (W.neg_mem hy) (-(1/L)) (by
      rw [neg_mul,one_div,inv_mul_cancel₀ h.positive.ne',neg_smul,one_smul,
        ← hxy,neg_add_rev]
      abel)
    rw [h₁,map_zero,neg_eq_zero.mp h₂,add_zero] at hxy
    have hh := h.unit L
    change 0 = mfderiv Iᵣ I c L (1:ℝ) at hxy
    rw [← hxy,map_zero] at hh
    exact zero_ne_one hh
  rw [he,← Submodule.finrank_sup_add_finrank_inf_eq,hz,finrank_bot,add_zero]
  exact Submodule.finrank_lt hlt

variable [T2Space (TangentBundle I M)] [ConnectedSpace M]

theorem sum_lt (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hb : 0 < b) (hr : LowerBK g J b) {x y : M} (hne : x ≠ y)
    (hm : IsLocalMin (logCost P Q) (x,y)) (hp : Regular hn P) (hq : Regular hn Q)
    (U : Submodule ℝ (TangentSpace I x)) (W : Submodule ℝ (TangentSpace I y))
    (ha : ∀ u ∈ U, levi hn J P x u ≤ b/6 * g.inner x u u)
    (hd : ∀ w ∈ W, levi hn J Q y w ≤ b/6 * g.inner y w w) :
    Module.finrank ℝ U + Module.finrank ℝ W < Module.finrank ℝ E := by
  obtain ⟨c,L,h⟩ := closest hn hc isCompact_singleton isCompact_singleton
    (singleton_nonempty x) (singleton_nonempty y) (disjoint_singleton.mpr hne)
  have h₀ : c 0 = x := h.left
  have hL : c L = y := h.right
  subst x y
  exact h.sum_lt hk hb hr hm hp hq U W ha hd


end AncientKRF.Frankel
end
