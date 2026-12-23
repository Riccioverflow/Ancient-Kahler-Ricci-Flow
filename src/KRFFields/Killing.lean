import KRFFields.Local
import KRFFields.Field
import KRFFields.Isometry
import DifferentialGeometry.Geometry.Connection.GlobalParallelLineSplitting
import DifferentialGeometry.Analysis.ODE.Flow.Complete

/-!
# A parallel translation field becomes a Killing field for every later slice

The choice of a shifted parameter for the flow derivative follows
DifferentialGeometry/Geometry/Connection/GlobalParallelLineSplitting.lean
(Apache-2.0, see DifferentialGeometry-LICENSE and DifferentialGeometry-NOTICE).
-/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.LieDerivative
open DifferentialGeometry.Analysis.ODE
namespace AncientKRF
set_option maxHeartbeats 850000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}

omit [CompleteSpace E] in
theorem killing_of_flow_isometric (g : SmoothRiemannianMetric I M) (X : SmoothField I M)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    (h : ∀ t, pullbackMetricCross g (curveAtDiffeomorph X X.contMDiff hc t) = g) :
    KillingField g X := by
  let F : ℝ → M ≃ₘ⟮I, I⟯ M := fun u => curveAtDiffeomorph X X.contMDiff hc (u + (-1))
  have hode : ∀ y : M, ∀ u ∈ Ioo (0 : ℝ) 2,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun a : ℝ => F a y) (Ici (0 : ℝ)) u
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (F u y))) := by
    intro y u _
    exact (((curveAt_integralCurve X hc y).comp_add (-1)) u).hasMFDerivWithinAt
  have hj : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => F q.1 q.2) := by
    have hi : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (q.1 + (-1), q.2)) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    exact (contMDiff_globalFlow_joint_of_complete X X.contMDiff hc).comp hi
  intro x v w
  have d := (flow_metric_pairing_hasDerivWithinAt g (fun _ => X) 2 F hode
    hj.contMDiffOn 1 (by norm_num) x v w).hasDerivAt (Ici_mem_nhds (by norm_num : (0:ℝ) < 1))
  have he : (fun u : ℝ => g.inner (F u x) (mfderiv I I (F u) x v)
      (mfderiv I I (F u) x w)) = fun _ => g.inner x v w := by
    funext u
    change (pullbackMetricCross g (F u)).inner x v w = _
    rw [show pullbackMetricCross g (F u) = g from h _]
  have hi : (F 1 : M → M) = id := by
    funext y
    simp only [F, curveAtDiffeomorph_apply, add_neg_cancel, curveAt_zero, id_eq]
  rw [he, hi, mfderiv_id] at d
  rw [← cartan_formula_for_lie_deriv_metric]
  exact d.unique (hasDerivAt_const _ _)

variable [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [NeZero (Module.finrank ℝ E)]

theorem EternalKappaSolution.killing_later (h : EternalKappaSolution S J κ)
    {a b : ℝ} (hab : a ≤ b) (X : SmoothField I M)
    (hp : ParallelField (S.metric a) X) : KillingField (S.metric b) X := by
  let y := Classical.arbitrary M
  have pc : ParallelOn (S.metric a) univ X :=
    ⟨fun z _ => X.contMDiff z, fun z _ => hp z⟩
  have hc := exists_globalIntegralCurve_of_linearGrowth (S.metric a) (h.complete a) X
    X.contMDiff y (Real.sqrt_nonneg ((S.metric a).inner y (X y) (X y))) (fun z => by
      rw [pc.inner_eq pc isOpen_univ isPreconnected_univ (mem_univ z) (mem_univ y)]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
        (le_add_of_nonneg_right ENNReal.toReal_nonneg))
  apply killing_of_flow_isometric _ X hc
  intro t
  apply h.preserve_isometry hab
  apply SmoothRiemannianMetric.ext_inner
  exact globalIntegralCurve_inner_eq_of_parallel_section _ X hc hp t

end AncientKRF
