import FullKRF.ForwardExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.FiniteGluing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.Compact
import DifferentialGeometry.Geometry.Curvature.RicciPullback

/-! # A smooth ancient endpoint allows a strictly longer forward solution -/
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
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.RicciFlow

namespace Forward

variable [CompactSpace M] {T : ℝ}

open DifferentialGeometry.Geometry.Metric.Family

def relocate {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (F : AncientFlow (𝓡 n) N) (e : M ≃ₘ⟮𝓡 n,𝓡 n⟯ N) : AncientFlow (𝓡 n) M where
  S := ⟨fun t => pullbackMetricCross (F.S.metric t) e⟩
  complete _ _ := RiemannianMetricComplete.of_compact _
  smooth := by
    apply metricCLMSection_jointContMDiffOn_of_chartGram_on
    apply chartGramMatrix_joint_contMDiffOn_of_pullback F.S.metric (Iic 0) F.smooth _ e e.contMDiff
    exact fun _ _ x v w => pullbackMetricCross_inner _ e x v w
  equation t ht x v w := by
    have h := F.equation t ht (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w)
    rw [metricRicciAt_apply_eq_ricciTensor] at h
    simp only [metricRicciAt_apply_eq_ricciTensor,ricciTensor_pullbackMetricCross,
      pullbackMetricCross_inner]
    exact h

theorem restart (F : AncientFlow (𝓡 n) M) (hT : 0 < T) :
    ∃ u : ℝ, T < u ∧ Nonempty (FlowTo (F.S.metric (-T)) u) := by
  obtain ⟨d,hd,Q,hQ,_,hj,hp⟩ := exists_completeBoundedCurvatureSolutionOn_of_compact (F.S.metric 0)
  let time : Fin 3 → ℝ := ![-T-1,0,d/2]
  have htime : StrictMono time := by
    refine Fin.strictMono_iff_lt_succ.mpr (fun i => ?_)
    fin_cases i
    · change -T-1 < 0
      linarith
    · exact half_pos hd
  let g : Fin 2 → ℝ → SmoothRiemannianMetric (𝓡 n) M := ![F.S.metric,Q.solution.metric]
  have hs : ∀ i : Fin 2, JointSmooth (I := 𝓡 n) (M := M) ⟨g i⟩
      (Icc (time i.castSucc) (time i.succ)) := by
    intro i
    fin_cases i
    · exact F.smooth.restrict (fun _ h => h.2)
    · exact hj.mono (prod_mono (fun t ht => ⟨ht.1,lt_of_le_of_lt ht.2 (half_lt_self hd)⟩)
        (Subset.refl _))
  have he : ∀ i : Fin 2, ∀ t ∈ Ioo (time i.castSucc) (time i.succ),
      ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x, HasDerivAt (fun s => (g i s).inner x v w)
        (-2 * ricciTensor (g i t) x v w) t := by
    intro i t ht x v w
    fin_cases i
    · rw [← metricRicciAt_apply_eq_ricciTensor]
      have ht' : t < 0 := ht.2
      exact (F.equation t ht'.le x v w).hasDerivAt (Iic_mem_nhds ht')
    · have ht' : 0 < t := ht.1
      exact (hp t ⟨ht'.le,lt_trans ht.2 (half_lt_self hd)⟩ x v w).hasDerivAt (Ici_mem_nhds ht')
  have hm : ∀ i : Fin 1, g i.castSucc (time i.succ.castSucc) =
      g i.succ (time i.succ.castSucc) := by
    intro i
    fin_cases i
    exact hQ.symm
  obtain ⟨k,hk,hsmooth,hsol⟩ := exists_isSolutionOn_finite_gluing 1 time htime g hs he hm
  let a := fun u : ℝ => k (-T+u)
  have ha : JointSmooth (I := 𝓡 n) (M := M) ⟨a⟩ (Ico 0 (T+d/2)) := by
    have h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => -T + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    apply ContMDiffOn.comp hsmooth ((h.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    intro q hq
    exact ⟨⟨show -T-1 ≤ -T + q.1 by linarith [hq.1.1],
      show -T + q.1 ≤ d/2 by linarith [hq.1.2]⟩,trivial⟩
  have hpde : ∀ t ∈ Ico 0 (T+d/2), ∀ x : M, ∀ v w : TangentSpace (𝓡 n) x,
      HasDerivWithinAt (fun u => (a u).inner x v w)
        (-2 * ricciTensor (a t) x v w) (Ici 0) t := by
    intro t ht x v w
    have hm' : -T+t ∈ Ioo (-T-1) (d/2) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hl := metricDerivAt _ hsol ⟨-T+t,hm'⟩ x v w
    rw [SolutionFamily.ricciAt,metricRicciAt_apply_eq_ricciTensor] at hl
    exact (hl.comp_const_add (-T) t).hasDerivWithinAt
  have hgr := chartGramMatrix_joint_contMDiffOn a (Ico 0 (T+d/2)) ha
  have ht : 0 < T+d/2 := by positivity
  refine ⟨T+d/2,by linarith,⟨⟨ht,⟨a⟩,solutionOn_of_joint ht a hgr hpde,?_,hgr,hpde⟩⟩⟩
  change k (-T+0) = _
  rw [add_zero]
  exact hk 0 (-T) ⟨by change -T-1 ≤ -T; linarith,neg_nonpos.mpr hT.le⟩

end Forward

end Paper
end AncientKRF
end
