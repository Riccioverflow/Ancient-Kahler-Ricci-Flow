import FullKRF.LiftOpen
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Eventual lifting on any compact part of a simply connected manifold -/
noncomputable section
open Function Set Filter
open scoped Topology
namespace AncientKRF.Exhaustion
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {q : Z → Y} {f : ℕ → X → Y}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [T2Space X]

theorem patch_neighborhood (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsCompact (closure U) ∧ SimplyConnectedSpace U := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  have hs : Metric.ball (e x) r ⊆ e.symm.source := Metric.ball_subset_closedBall.trans hr'
  let U := e.symm '' Metric.ball (e x) r
  have hxU : x ∈ U := ⟨e x,Metric.mem_ball_self hr,e.left_inv hx⟩
  refine ⟨U,e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hs,hxU,?_,?_⟩
  · have hc := (isCompact_closedBall (e x) r).image_of_continuousOn
      (e.symm.continuousOn.mono hr')
    exact hc.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono Metric.ball_subset_closedBall) hc.isClosed)
  · let h := e.symm.homeomorphOfImageSubsetSource hs (rfl : e.symm '' Metric.ball (e x) r = U)
    let : ContractibleSpace U := h.contractibleSpace_iff.mp (Metric.contractibleSpace_ball hr)
    infer_instance

include E in
theorem lift_compact [SimplyConnectedSpace X]
    (hq : IsCoveringMap q) (hs : Surjective q) (hf : OnCompacts f)
    {K : Set X} (hc : IsCompact K) :
    ∀ᶠ i in atTop, ∃ r : X → Z, ContinuousOn r K ∧ EqOn (q ∘ r) (f i) K := by
  classical
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  let a := Classical.arbitrary X
  let e : ∀ i, q ⁻¹' {f i a} := fun i => ⟨(hs _).choose,(hs _).choose_spec⟩
  obtain ⟨w,hw⟩ := preferred_exists hq hf e
  apply lift_compact_of_local (w := w) hq hc
  intro x
  obtain ⟨U,hu,hx,hcU,hsc⟩ := patch_neighborhood E x
  let : LocallyPathConnectedSpace U := hu.locallyPathConnectedSpace
  exact ⟨U,hu,hx,hw.local_lift hf hx hcU⟩

end AncientKRF.Exhaustion
end
