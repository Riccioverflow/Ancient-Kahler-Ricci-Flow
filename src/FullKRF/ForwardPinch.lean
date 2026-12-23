import FullKRF.ForwardBarrier
import FullKRF.ForwardMaximal

/-! # A uniform curvature cone up to the maximal time of forward evolution -/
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

open Isotropic Isotropic.Deform
variable [SimplyConnectedSpace M] [NeZero n] (P : FlowTo (F.S.metric (-1)) T)

theorem initial_pinching (h : RealKappa F κ) (ht' : t < 0) (hi : StrictPIC2 (F.S.metric t)) :
    ∃ s : ℝ, 0 < s ∧ (n:ℝ)*s < 1 ∧
      Strict (F.S.metric t) s ∧ floor (F.S.metric t) s := by
  have hp := h.compact_positive t ht'
  obtain ⟨r,hr,x,a,ha,he⟩ := attained F ht' hp
  have hn : a ≠ 0 := by intro he; simp [he] at ha
  have hr' := h.pic.positive_compact ht' x a hn
  rw [he] at hr'
  have hr₀ := pos_of_mul_pos_left hr' (hp x).le
  have hd : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨s,hs,hh⟩ := (strict_iff.mpr hi).extend (planes_compact F ht')
    (lt_min hr₀ (show 0 < 1/(n:ℝ) by positivity))
  have hf := hr.mono (lt_min_iff.mp hs.2).1.le hp
  have hq : (n:ℝ)*(s/2) < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hd).mp ((half_lt_self hs.1).trans (lt_min_iff.mp hs.2).2)
  exact ⟨s/2,half_pos hs.1,hq,hh.half_strict hf hs.1 hp,hf.mono (half_lt_self hs.1).le hp⟩

theorem pinching (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1))) :
    ∃ s : ℝ, 0 < s ∧ (n:ℝ)*s < 1 ∧ ∀ t ∈ Ico 0 T,
      Strict (P.S.metric t) s ∧ floor (P.S.metric t) s := by
  obtain ⟨s,hs,hs',hg,hf⟩ := initial_pinching h (by norm_num : (-1:ℝ) < 0) hi
  refine ⟨s,hs,hs',?_⟩
  intro t ht
  obtain ⟨u,htu,hu⟩ := exists_between ht.2
  rw [← slice_metric P hu ht.1]
  have he := (slice_metric P hu (le_refl 0)).trans P.start
  apply preserve_without_future_bounds (F := slice P hu)
    (sub_le_sub ht.1 le_rfl : 0 - u ≤ t - u) (sub_neg.mpr htu) _
    (slice_positive P h hu) hs hs' (he.symm ▸ hf) (he.symm ▸ hg)
  intro q hq x
  have hq' : u + q < 0 := by linarith
  change RealPropagation.RicNonneg ((joined P).metric (u+q)) x
  rw [joined_left P (hq'.trans P.time_pos) (hq'.trans zero_lt_one)]
  exact (h.pic _ (by linarith) x).ricci x

theorem strict_forward (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1)))
    (ht : t ∈ Ico 0 T) : StrictPIC2 (P.S.metric t) := by
  obtain ⟨s,hs,_,hp⟩ := pinching P h hi
  obtain ⟨ha,hb⟩ := hp t ht
  exact strict_iff.mp (ha.positive hb hs (scalar_positive P h ht))

theorem slice_pic (h : RealKappa F κ) (hi : StrictPIC2 (F.S.metric (-1))) (hb : b < T) :
    WeakPIC2 (slice P hb) := by
  intro r hr x
  change PIC2 (paperRm ((joined P).metric (b+r)) x)
  have hu := lt_of_le_of_lt (add_le_of_nonpos_right hr) hb
  rcases le_or_gt 0 (b+r) with hn|hn
  · rw [joined_right P hn]
    exact (strict_forward P h hi ⟨hn,hu⟩).weak x
  rw [joined_left P hu (hn.trans zero_lt_one)]
  exact h.pic _ (by linarith) x

end Forward

end Paper
end AncientKRF
end
