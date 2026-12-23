import KRFRank.ClosestTransport
import KRFRank.ClosestLine

/-! # Frankel dimension estimate along a minimizing segment -/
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

open Construction Soliton


theorem Closest.dimension (h : Closest g A B c L) (hk : IsKahler g J)
    (hb : TwoPlanes.StrictBK g J)
    (U : Submodule ℝ (TangentSpace I (c 0))) (W : Submodule ℝ (TangentSpace I (c L)))
    (ha : ∀ u ∈ U, AlongSet g hn A (c 0) u ∧ AlongSet g hn A (c 0) (J (c 0) u))
    (hd : ∀ w ∈ W, AlongSet g hn B (c L) w ∧ AlongSet g hn B (c L) (J (c L) w)) :
    Module.finrank ℝ U + Module.finrank ℝ W < Module.finrank ℝ E := by
  let P := U.map h.pmove.toLinearMap
  have he : Module.finrank ℝ U = Module.finrank ℝ P := (h.pmove.submoduleMap U).finrank_eq
  have hz : P ⊓ W = ⊥ := by
    apply eq_bot_iff.mpr
    rintro w ⟨hw,hw'⟩
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
    obtain ⟨V,h₀,hL,hs,hp,hnorm,_⟩ := h.field v
    subst v
    change h.pmove (V 0) ∈ W at hw'
    rw [← hL] at hw'
    have hx := h.no_line hk hb hs hp hnorm (ha _ hv).1 (ha _ hv).2 (hd _ hw').1 (hd _ hw').2
    change h.pmove (V 0) = 0
    rw [hx,map_zero]
  have hlt : P ⊔ W ≠ ⊤ := by
    intro htop
    have hm : vel L ∈ P ⊔ W := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hm
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨w,rfl⟩ := h.pmove.surjective y
    have h₁ := h.moved_normal v (Or.inl (ha _ hv).1)
    have h₂ := h.moved_normal w (Or.inr (hd _ hy).1)
    have hp : g.inner (c L) (h.pmove v + h.pmove w) (vel L) = 0 := by
      rw [map_add,add_apply,h₁,h₂,add_zero]
    change h.pmove v + h.pmove w = _ at hxy
    rw [hxy] at hp
    exact one_ne_zero ((h.unit L).symm.trans hp)
  rw [he,← Submodule.finrank_sup_add_finrank_inf_eq,hz,finrank_bot,add_zero]
  exact Submodule.finrank_lt hlt

end AncientKRF.Frankel
end
