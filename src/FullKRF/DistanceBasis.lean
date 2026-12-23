import FullKRF.FactorDistance

/-! # Selecting a full coordinate system from a separating family of covectors -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace DistanceCharts

open Module Submodule
theorem select {V ι : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : ι → Module.Dual ℝ V)
    (h : ∀ x : V, (∀ i : ι, D i x = 0) → x = 0) :
    ∃ f : Fin (finrank ℝ V) → ι, ∀ x : V, (∀ j, D (f j) x = 0) → x = 0 := by
  classical
  obtain ⟨κ,a,_,he,hi⟩ := exists_linearIndependent' ℝ D
  let : Finite κ := hi.finite
  let : Fintype κ := Fintype.ofFinite _
  have hb : (span ℝ (range D)).dualCoannihilator = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    rw [Submodule.mem_bot]
    apply h
    change x ∈ ((span ℝ (range D)).dualCoannihilator : Set V) at hx
    rw [coe_dualCoannihilator_span] at hx
    exact fun i => hx _ (mem_range_self i)
  have hc := Subspace.finrank_add_finrank_dualCoannihilator_eq (span ℝ (range (D ∘ a)))
  rw [finrank_span_eq_card hi,he,hb,finrank_bot,add_zero] at hc
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨a ∘ e.symm,fun x hx => ?_⟩
  rw [← Submodule.mem_bot (R := ℝ)]
  rw [← hb,← he]
  change x ∈ ((span ℝ (range (D ∘ a))).dualCoannihilator : Set V)
  rw [coe_dualCoannihilator_span]
  rintro _ ⟨i,rfl⟩
  simpa only [Function.comp_apply,e.symm_apply_apply] using hx (e i)

end DistanceCharts

end Paper
end AncientKRF
end
