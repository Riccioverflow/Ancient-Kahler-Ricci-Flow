import KRFRank.Forward
import KRFRank.RigidMaps
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Product
import DifferentialGeometry.Geometry.Metric.Product.Completeness
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # Isometries of the doubled solution propagate forward -/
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
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {J : TangentJ I M} {κ : ℝ}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField.Coordinates
open Rectangles
set_option backward.isDefEq.respectTransparency false

local notation "I₂" => ModelWithCorners.prod I I
local notation "D" => Module.finrank ℝ (E × E)

omit [I.Boundaryless] [T2Space M] in
theorem rm_component_unit_bound (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 4 → TangentSpace I x) (hv : ∀ i, g.inner x (v i) (v i) ≤ 1) :
    |metricRm04At g x v| ≤ rmNorm g x := by
  apply (abs_apply_le_sqrt_normSq_mul_prod g x 4 (metricRm04At g x) v).trans
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => Real.sqrt_nonneg _) (fun i _ =>
    Real.sqrt_le_one.mpr (hv i))

theorem rm_doubled_bound (g : SmoothRiemannianMetric I M) {C : ℝ} (h : ∀ x, rmNorm g x ≤ C)
    (z : M × M) :
    normSq0S (g.prod g) z 4 (metricRm04At (g.prod g) z) ≤
      (Fintype.card (Fin 4 → Fin D) : ℝ) * (C+C)^2 := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis (g.prod g) z
  rw [normSq0S_identity_eq_sum_sq (g.prod g) z 4 b
      (metricInverseInBasis_identity_of_orthonormal (g.prod g) b hb)]
  have hn (x : M) (v : TangentSpace I x) : 0 ≤ g.inner x v v := by
    by_cases he : v = 0
    · simp [he]
    exact (g.pos x v he).le
  have hl (i) : g.inner z.1 (b i).1 (b i).1 ≤ 1 ∧ g.inner z.2 (b i).2 (b i).2 ≤ 1 := by
    have hi := hb i i
    simp only [↓reduceIte,SmoothRiemannianMetric.prod_inner] at hi
    constructor <;> linarith [hn z.1 (b i).1,hn z.2 (b i).2]
  refine le_trans (Finset.sum_le_sum (g := fun _ => (C+C)^2) ?_) ?_
  · intro f _
    rw [component0S_apply,metricRm04At_productMetric_apply,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add
      ((rm_component_unit_bound g z.1 _ (fun i => (hl (f i)).1)).trans (h z.1))
      ((rm_component_unit_bound g z.2 _ (fun i => (hl (f i)).2)).trans (h z.2)))) 2
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_rfl

variable [SigmaCompactSpace M] [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
  {F : AncientFlow I M}

theorem AncientFlow.KappaSolution.double_isometry (h : F.KappaSolution J κ)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) (f : (M × M) ≃ₘ⟮I₂, I₂⟯ M × M)
    (hf : pullbackMetricCross ((F.S.metric a).prod (F.S.metric a)) f =
      (F.S.metric a).prod (F.S.metric a)) :
    pullbackMetricCross ((F.S.metric b).prod (F.S.metric b)) f =
      (F.S.metric b).prod (F.S.metric b) := by
  rcases hab.eq_or_lt with rfl | lt
  · exact hf
  let : NeZero (Module.finrank ℝ (E × E)) := by
    rw [Module.finrank_prod]
    exact ⟨by have := NeZero.ne (Module.finrank ℝ E); omega⟩
  obtain ⟨C,_,hC⟩ := h.bounded
  have hc := F.complete (a-1) (by linarith)
  exact RicciFlow.pullbackMetricCross_eq_of_initial_isometry_of_complete_bounded_curvature
    (F.S.prod F.S) (RicciFlow.isSolutionOn_prod F.S F.onPast F.S F.onPast)
    (sub_lt_self a one_pos) lt (fun _ ht => ht.2.trans hb)
    (fun _ ht => ht.2.trans_le hb) (hc.prod hc)
    (show 0 ≤ (Fintype.card (Fin 4 → Fin D) : ℝ) * (C+C)^2 by positivity)
    (fun t ht z => rm_doubled_bound _ (hC t (ht.2.trans hb)) z) f hf b ⟨lt.le,le_rfl⟩

end AncientKRF
end
