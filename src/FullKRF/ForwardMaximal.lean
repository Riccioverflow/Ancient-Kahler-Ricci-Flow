import FullKRF.ForwardTime
import FullKRF.ForwardExtension
import FullKRF.CompactPositive

/-! # Maximal forward evolution and positive scalar curvature for a compact ancient solution -/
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

variable [ConnectedSpace M] [NeZero n]

omit [NeZero n] in
theorem minimum (F : AncientFlow (𝓡 n) M) :
    ∃ c : ℝ, InitialScalarMinimum
      (fun _t x => metricScalarAt (F.S.metric (-1)) x) c := by
  have hc : Continuous (fun x => metricScalarAt (F.S.metric (-1)) x) :=
    F.onPast.scalarCont.comp_continuous (f := fun x => (-1,x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨by show (-1:ℝ) ≤ 0; norm_num,mem_univ _⟩)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  exact ⟨_,x,rfl,fun y => hx (mem_univ y)⟩

theorem maximal (h : RealKappa F κ) :
    ∃ T : ℝ, ∃ P : FlowTo (F.S.metric (-1)) T, isMaximalAtTerminalTime P.S 0 T := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  obtain ⟨c,hc⟩ := minimum F
  apply exists_maximal_flowTo_of_bddAbove
  refine ⟨n / (2 * c),?_⟩
  rintro T ⟨P⟩
  exact (lifespan_le _ (finrank_euclideanSpace_fin) (NeZero.pos n)
    (h.compact_positive (-1) (by norm_num)) P.time_pos hc P.S P.isSolution P.start).1

variable (P : FlowTo (F.S.metric (-1)) T)

theorem scalar_positive (h : RealKappa F κ) (ht : t ∈ Ico 0 T) (x : M) :
    0 < metricScalarAt (P.S.metric t) x := by
  obtain ⟨c,hc⟩ := minimum F
  have hp := h.compact_positive (-1) (by norm_num)
  have hcp := InitialScalarMinimum.pos_of_forall_pos hc hp
  obtain ⟨hT,hl⟩ := lifespan_le _ finrank_euclideanSpace_fin (NeZero.pos n)
    hp P.time_pos hc P.S P.isSolution P.start
  rcases ht.1.eq_or_lt with he|ht'
  · rw [← he,P.start]
    exact hp x
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  exact lt_of_lt_of_le
    (div_pos hcp (scalarLowerBarrier_denominator_pos_of_lt_blowup hn hcp (ht.2.trans_le hT)))
    (hl t ht' ht.2 (ht.2.trans_le hT) x)

theorem slice_positive (h : RealKappa F κ) (hb : b < T) (t : ℝ) (ht : t < 0) (x : M) :
    0 < metricScalarAt ((slice P hb).S.metric t) x := by
  have hu := lt_of_le_of_lt (add_le_of_nonpos_right ht.le) hb
  change 0 < metricScalarAt ((joined P).metric (b+t)) x
  rcases le_or_gt 0 (b+t) with hn|hn
  · rw [joined_right P hn]
    exact scalar_positive P h ⟨hn,hu⟩ x
  rw [joined_left P hu (hn.trans zero_lt_one)]
  exact h.compact_positive _ (by linarith) x

end Forward

end Paper
end AncientKRF
end
