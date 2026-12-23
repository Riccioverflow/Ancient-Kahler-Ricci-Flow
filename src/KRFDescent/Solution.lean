import KRFDescent.Cross
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Transport of an eternal solution through a fixed diffeomorphism. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

namespace AncientKRF.Descent
set_option maxHeartbeats 900000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CompleteSpace F] {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]


open Metric.SolutionBasic Metric.Convergence.Naturality

variable [I.Boundaryless] [J.Boundaryless] {A : TangentJ J N}

theorem bk_cross (Φ : M ≃ₘ⟮I,J⟯ N) {g : SmoothRiemannianMetric J N}
    (k : IsKahler g A) (x : M) (b : BKAt g A (Φ x)) :
    BKAt (pullbackMetricCross g Φ) (cross Φ A) x := by
  apply (complexBK_iff ((kahler_cross Φ k).identities x)).mpr
  intro v w
  unfold bisec paperRm
  rw [metricRm04Standard_pullbackCross,cross_apply,cross_apply]
  exact (complexBK_iff (k.identities (Φ x))).mp b _ _

variable [SigmaCompactSpace M] [SigmaCompactSpace N]
  {S : SolutionFamily (I := J) (M := N)} {κ : ℝ}

theorem solution_cross (Φ : M ≃ₘ⟮I,J⟯ N) (h : EternalKappaSolution S A κ) :
    EternalKappaSolution ⟨fun t => pullbackMetricCross (S.metric t) Φ⟩ (cross Φ A) κ := by
  obtain ⟨C,c,d⟩ := h.bounded
  refine ⟨fun t => RiemannianMetricComplete.pullbackCross _ Φ (h.complete t), ?_, ?_,
    fun t => kahler_cross Φ (h.kahler t),fun t x => bk_cross Φ (h.kahler t) x (h.bk t _),
    ⟨C,c,?_⟩, fun t => (h.nc t).cross Φ⟩
  · apply Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    exact Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback S.metric univ h.smooth
      _ Φ Φ.contMDiff (fun t _ x v w => pullbackMetricCross_inner _ _ x v w)
  · intro t x v w
    change HasDerivAt (fun s => (pullbackMetricCross (S.metric s) Φ).inner x v w)
      (-2 * metricRicciAt (pullbackMetricCross (S.metric t) Φ) x (vec2 v w)) t
    rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_cross,
      ← metricRicciAt_apply_eq_ricciTensor]
    exact h.equation t (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w)
  · intro t x
    exact (congrArg Real.sqrt (riemannNormSq_cross (S.metric t) Φ x)).trans_le (d t _)

end AncientKRF.Descent
