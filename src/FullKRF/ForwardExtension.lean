import FullKRF.Restriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow

/-! # Extending a compact ancient flow from a slice before the endpoint -/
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

def startSegment (F : AncientFlow (𝓡 n) M) : FlowTo (F.S.metric (-1)) 1 := by
  let g := fun u : ℝ => F.S.metric (-1 + u)
  have hs : JointSmooth (I := 𝓡 n) (M := M) ⟨g⟩ (Ico 0 1) := by
    have h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => -1 + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    exact ContMDiffOn.comp F.smooth
      ((h.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun q hy => ⟨show -1 + q.1 ≤ 0 from by linarith [hy.1.2],mem_univ _⟩)
  have hd : ∀ t ∈ Ico (0:ℝ) 1, ∀ x (v w : TangentSpace (𝓡 n) x),
      HasDerivWithinAt (fun u => (g u).inner x v w)
        (-2 * ricciTensor (g t) x v w) (Ici 0) t := by
    intro t ht x v w
    have ht' : -1 + t < 0 := by linarith [ht.2]
    have h₁ := (F.equation (-1+t) ht'.le x v w).hasDerivAt (Iic_mem_nhds ht')
    have h₂ := h₁.comp t ((hasDerivAt_id' t).const_add (-1))
    rw [mul_one] at h₂
    rw [← metricRicciAt_apply_eq_ricciTensor]
    exact h₂.hasDerivWithinAt
  have hj := Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn g (Ico 0 1) hs
  exact ⟨zero_lt_one,⟨g⟩,solutionOn_of_joint zero_lt_one g hj hd,
    show g 0 = _ by simp [g],hj,hd⟩

variable [NeZero n] (P : FlowTo (F.S.metric (-1)) T)

theorem initial_eq {t : ℝ} (ht : 0 ≤ t) (ht' : t < T) (h1 : t < 1) :
    P.S.metric t = F.S.metric (-1 + t) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  exact flow_to_eq P (startSegment F) ht ht' h1

def joined : SolutionFamily (I := 𝓡 n) (M := M) :=
  ⟨fun u => if u ≤ 0 then F.S.metric (-1 + u) else P.S.metric u⟩

theorem joined_left {u : ℝ} (hu : u < T) (h1 : u < 1) :
    (joined P).metric u = F.S.metric (-1 + u) := by
  change (if u ≤ 0 then _ else _) = _
  split
  · rfl
  · exact initial_eq P (le_of_not_ge ‹¬ u ≤ 0›) hu h1

theorem joined_right {u : ℝ} (hu : 0 ≤ u) :
    (joined P).metric u = P.S.metric u := by
  by_cases hz : u = 0
  · subst u
    rw [joined_left P P.time_pos zero_lt_one,add_zero,P.start]
  · exact ite_eq_right (not_le.mpr (lt_of_le_of_ne hu (Ne.symm hz)))

theorem smooth_joined : JointSmooth (joined P) (Iio T) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  by_cases hu : p.1 < 1
  · refine ⟨Iio 1 ×ˢ (univ : Set M),isOpen_Iio.prod isOpen_univ,⟨hu,trivial⟩,?_⟩
    have h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => -1 + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    have hs : JointSmooth (I := 𝓡 n) (M := M) ⟨fun t => F.S.metric (-1 + t)⟩ (Iio 1) :=
      ContMDiffOn.comp F.smooth
        ((h.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
        (fun q hy => ⟨show -1 + q.1 ≤ 0 from by linarith [show q.1 < 1 from hy.1],mem_univ _⟩)
    apply (ContMDiffOn.mono hs inter_subset_right).congr
    intro q hq
    rw [joined_left P hq.1.1 hq.2.1]
  · have hv := zero_lt_one.trans_le (le_of_not_gt hu)
    refine ⟨Ioo 0 T ×ˢ (univ : Set M),isOpen_Ioo.prod isOpen_univ,⟨⟨hv,hp.1⟩,trivial⟩,?_⟩
    have hs : JointSmooth P.S (Ioo 0 T) :=
      P.isSolution.smoothMetric.metricCLMSection_contMDiffOn (Subset.refl _)
    apply (ContMDiffOn.mono hs inter_subset_right).congr
    intro q hq
    rw [joined_right P hq.2.1.1.le]

theorem evolution_joined {u : ℝ} (hu : u < T) (x : M) (v w : TangentSpace (𝓡 n) x) :
    HasDerivAt (fun y => ((joined P).metric y).inner x v w)
      (-2 * metricRicciAt ((joined P).metric u) x (vec2 v w)) u := by
  by_cases h1 : u < 1
  · rw [joined_left P hu h1]
    have ht : -1 + u < 0 := by linarith
    have h₁ := (F.equation (-1+u) ht.le x v w).hasDerivAt (Iic_mem_nhds ht)
    have h₂ := h₁.comp u ((hasDerivAt_id' u).const_add (-1))
    rw [mul_one] at h₂
    refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hu,Iio_mem_nhds h1] with y hy hy'
    rw [joined_left P hy hy']
    rfl
  · have h0 := zero_lt_one.trans_le (le_of_not_gt h1)
    rw [joined_right P h0.le,metricRicciAt_apply_eq_ricciTensor]
    refine ((P.pde u ⟨h0.le,hu⟩ x v w).hasDerivAt (Ici_mem_nhds h0)).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds h0] with y hy
    rw [joined_right P hy]

/-- Slice the extended flow at any time before its terminal time. -/
def slice (hb : b < T) : AncientFlow (𝓡 n) M where
  S := ⟨fun t => (joined P).metric (b + t)⟩
  complete _ _ := RiemannianMetricComplete.of_compact _
  smooth := by
    have h : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t => b + t) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)
    exact ContMDiffOn.comp (smooth_joined P)
      ((h.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun _ hy => ⟨lt_of_le_of_lt (add_le_of_nonpos_right hy.1) hb,mem_univ _⟩)
  equation t ht x v w := by
    have h₁ := evolution_joined P (lt_of_le_of_lt (add_le_of_nonpos_right ht) hb) x v w
    have h₂ := h₁.comp t ((hasDerivAt_id' t).const_add b)
    rw [mul_one] at h₂
    exact h₂.hasDerivWithinAt

theorem slice_metric (hb : b < T) {u : ℝ} (hu : 0 ≤ u) :
    (slice P hb).S.metric (u - b) = P.S.metric u := by
  change (joined P).metric (b + (u - b)) = _
  rw [add_sub_cancel,joined_right P hu]

end Forward

end Paper
end AncientKRF
end
