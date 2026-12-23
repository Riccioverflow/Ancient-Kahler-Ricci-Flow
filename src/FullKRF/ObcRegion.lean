import FullKRF.ObcDistance
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity

/-! # A compact region containing the moving balls and a curvature bound there -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set Harnack Harnack.Jets Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Family
open scoped Topology
variable {S : SolutionFamily (I := I) (M := M)} {x : M} {f k : ℝ → M → ℝ}
  {a b c t A D L : ℝ}

open DifferentialGeometry.RicciFlow
open scoped ENNReal
variable [I.Boundaryless] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {o : M}

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
theorem bound_region (F : AncientFlow I M) {U : Set M} (hU : IsCompact U)
    (a : ℝ) (hb : b < 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc a b, ∀ x ∈ U, rmNorm (F.S.metric t) x ≤ L := by
  have hc : ContinuousOn (fun p : ℝ × M => rmNorm (F.S.metric p.1) p.2) (Icc a b ×ˢ U) :=
    F.onPast.continuousOn_rmNormSq.sqrt.mono (fun _ h => ⟨h.1.2.trans hb.le,mem_univ _⟩)
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod hU).bddAbove_image hc
  exact ⟨max L 0,le_max_right _ _,fun t ht x hx =>
    (hL ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_left _ _)⟩

theorem compact_region (F : AncientFlow I M) (o : M) (a R : ℝ) (hb : b < 0) :
    ∃ U : Set M, IsCompact U ∧
      ∀ t ∈ Icc a b, ∀ x, radius F.S o t x ≤ R → x ∈ U := by
  obtain ⟨U,hU,h⟩ := Comparison.exists_compact_riemannianEDistOf_le_of_isCompact
    F.S.metric F.onPast.smoothMetric.metricTensor_cont
    (isCompact_Icc (a := a) (b := b)) (fun _ h => h.2.trans hb.le)
    (fun s h => F.complete s (h.2.trans hb.le)) o R
  refine ⟨U,hU,fun t ht x hx => h t ht x ?_⟩
  have he := ENNReal.ofReal_le_ofReal hx
  rwa [radius,ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)] at he

end AncientKRF.Paper.Orthogonal
end
