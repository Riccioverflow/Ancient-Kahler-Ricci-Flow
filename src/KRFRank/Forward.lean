import KRFRank.Result
import KRFFields.Spanning

/-! # Propagation of isometries and parallel fields up to the last slice -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {J : TangentJ I M} {κ : ℝ}
variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]


variable {F : AncientFlow I M}

omit [T2Space (TangentBundle I M)] in
theorem AncientFlow.KappaSolution.preserve_isometry (h : F.KappaSolution J κ)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (f : M ≃ₘ⟮I, I⟯ M)
    (hf : pullbackMetricCross (F.S.metric a) f = F.S.metric a) :
    pullbackMetricCross (F.S.metric b) f = F.S.metric b := by
  rcases hab.eq_or_lt with rfl | lt
  · exact hf
  obtain ⟨C,_,hC⟩ := h.bounded
  refine RicciFlow.pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
    F.S F.onPast (sub_lt_self a one_pos) lt (fun _ ht => ht.2.trans hb)
    (fun _ ht => ht.2.trans_le hb) (F.complete (a-1) (by linarith)) (sq_nonneg C)
    ?_ f hf b ⟨lt.le, le_rfl⟩
  intro t ht x
  have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hC t (ht.2.trans hb) x) 2
  rw [Real.sq_sqrt (normSq0S_nonneg _ _ _ _)] at q
  exact q


theorem AncientFlow.KappaSolution.killing_later (h : F.KappaSolution J κ)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (X : SmoothField I M)
    (hp : ParallelField (F.S.metric a) X) : KillingField (F.S.metric b) X := by
  let y := Classical.arbitrary M
  have pc : ParallelOn (F.S.metric a) univ X :=
    ⟨fun z _ => X.contMDiff z, fun z _ => hp z⟩
  have hc := exists_globalIntegralCurve_of_linearGrowth (F.S.metric a) (F.complete a (hab.trans hb)) X
    X.contMDiff y (Real.sqrt_nonneg ((F.S.metric a).inner y (X y) (X y))) (fun z => by
      rw [pc.inner_eq pc isOpen_univ isPreconnected_univ (mem_univ z) (mem_univ y)]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (le_add_of_nonneg_right ENNReal.toReal_nonneg))
  apply killing_of_flow_isometric _ X hc
  intro t
  apply h.preserve_isometry hab hb
  apply SmoothRiemannianMetric.ext_inner
  exact globalIntegralCurve_inner_eq_of_parallel_section _ X hc hp t


theorem AncientFlow.KappaSolution.parallel_later (h : F.KappaSolution J κ)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (X : SmoothField I M)
    (hp : ParallelField (F.S.metric a) X) : ParallelField (F.S.metric b) X := by
  have k := h.kahler a (hab.trans hb)
  exact hp.of_killing_pair k (h.kahler b hb) (h.killing_later hab hb X hp)
    (h.killing_later hab hb (k.rotate X) (k.rotate_parallel hp))

theorem AncientFlow.KappaSolution.null_later (h : F.KappaSolution J κ)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (X : SmoothField I M)
    (hp : ParallelField (F.S.metric a) X) (x : M) :
    X x ∈ (ricciSharp (F.S.metric b) x).ker := by
  rw [(h.kahler b hb).sharp_null_iff x (h.bk b hb x)]
  exact (h.parallel_later hab hb X hp).ricci_null (h.kahler b hb) x (h.bk b hb x)

end AncientKRF
