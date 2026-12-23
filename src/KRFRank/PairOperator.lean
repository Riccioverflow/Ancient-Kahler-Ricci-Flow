import KRFRank.PairBasis
import KRFRank.LineSpan

/-! # Real curvature operator from tests on differences of complex lines -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF.TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {x : M} {e : Fin 4 → TangentSpace I x}


open KahlerIdentities

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E]
  [FiniteDimensional ℝ E] in
theorem Adapted.span (he : Adapted g J x e) (hd : Module.finrank ℝ E = 4)
    (z : TangentSpace I x) : ∃ a b c d : ℝ,
     a • e 0 + b • J x (e 0) + c • e 2 + d • J x (e 2) = z := by
  rw [← he.first,← he.second]
  exact ⟨_,_,_,_,he.coordinates hd z⟩

theorem operator_of_difference (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4)
    (hp : ∀ u v, 0 ≤ difference (paperRm g x) (J x) u v) :
    metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) := by
  obtain ⟨e,he⟩ := exists_adapted hk hd x
  have h := hk.identities x
  have hpos := h.span_operator (paperRm_smul g x) ((complexBK_iff h).mp hb) hp
    (e 0) (e 2) (he.span hd)
  rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
  intro n a v w
  have hs (u v y z : TangentSpace I x) :
      metricRm04StandardAt g x u v y z = paperRm g x u v z y := by
    rw [show metricRm04StandardAt g x u v y z = -paperRm g x u v y z by simp [paperRm],
      h.pair u v y z,h.skew y z,neg_neg,h.pair]
  simp_rw [hs]
  exact hpos n a v w

end AncientKRF.TwoPlanes
end
