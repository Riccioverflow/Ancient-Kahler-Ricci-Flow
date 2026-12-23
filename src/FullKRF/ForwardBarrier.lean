import FullKRF.PicStrictForward

/-! # One-sided propagation to the first possible loss of strict PIC₂ -/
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
open DifferentialGeometry.RicciFlow
namespace Isotropic.Deform
variable {a : ℝ}

theorem floor_endpoint (ht : t < 0) (ha : a < t)
    (hp : ∀ r ∈ Ioo a t, floor (F.S.metric r) s) : floor (F.S.metric t) s := by
  intro x v
  have hr : ContinuousAt (fun r => metricRicciAt (F.S.metric r) x (vec2 v v)) t :=
    ((ricciPairDeriv F.S F.onPast ⟨t,ht⟩ x v v).hasDerivAt (Iic_mem_nhds ht)).continuousAt
  simp_rw [metricRicciAt_apply_eq_ricciTensor] at hr
  have h₁ : ContinuousAt (fun r => metricScalarAt (F.S.metric r) x) t :=
    (F.onPast.scalarCont.continuousAt (prod_mem_nhds (Iic_mem_nhds ht) univ_mem)).comp (f := fun r => (r,x))
      (continuousAt_id.prodMk (continuousAt_const (y := x)))
  have h₂ := ((F.equation t ht.le x v v).hasDerivAt (Iic_mem_nhds ht)).continuousAt
  exact le_of_tendsto_of_tendsto ((h₁.const_mul s).mul h₂).continuousWithinAt
    (hr.continuousWithinAt (s := Iio t))
    (eventually_of_mem (Ioo_mem_nhdsLT ha) (fun r hr => hp r hr x v))

variable [CompactSpace M] [NeZero n]

theorem preserve_to (ha : a < b) (hb : b < 0)
    (hn : ∀ t < b, ∀ x, RealPropagation.RicNonneg (F.S.metric t) x)
    (hp : ∀ t < 0, ∀ x, 0 < metricScalarAt (F.S.metric t) x)
    (hs : 0 < s) (hs' : (n:ℝ)*s < 1) (hf : floor (F.S.metric a) s)
    (hi : Strict (F.S.metric a) s) :
    Holds (F.S.metric b) s ∧ floor (F.S.metric b) s := by
  have h (q : ℝ) (hq : q ∈ Ioo a b) :
      Strict (F.S.metric q) s ∧ floor (F.S.metric q) s := by
    have he (r : ℝ) : (earlier F hb).S.metric (r - b) = F.S.metric r := by
      change F.S.metric (b + (r-b)) = _
      rw [add_sub_cancel]
    rw [← he q]
    apply preserve (F := earlier F hb) (sub_le_sub hq.1.le le_rfl : a - b ≤ q - b)
      (sub_neg.mpr hq.2) (fun r hr => hn (b+r) (add_lt_of_neg_right b hr))
      (fun r hr => hp (b+r) (add_neg hb hr)) hs hs'
    · rwa [he]
    · rwa [he]
  have hf' := floor_endpoint (F := F) (s := s) hb ha fun q hq => (h q hq).2
  have hn' (x : M) : RealPropagation.RicNonneg (F.S.metric b) x := by
    intro v
    rw [metricRicciAt_apply_eq_ricciTensor]
    exact le_trans (mul_nonneg (mul_pos hs (hp b hb x)).le
      (metric_inner_self_nonneg (F.S.metric b) x v)) (hf' x v)
  exact ⟨holds_endpoint hb ha hn' (fun q hq => (h q hq).1.holds),hf'⟩

theorem preserve_without_future_bounds (hab : a ≤ b) (hb : b < 0)
    (hn : ∀ t < a, ∀ x, RealPropagation.RicNonneg (F.S.metric t) x)
    (hp : ∀ t < 0, ∀ x, 0 < metricScalarAt (F.S.metric t) x)
    (hs : 0 < s) (hs' : (n:ℝ)*s < 1) (hf : floor (F.S.metric a) s)
    (hi : Strict (F.S.metric a) s) :
    Strict (F.S.metric b) s ∧ floor (F.S.metric b) s := by
  have h₀ := hi.positive hf hs (hp a (hab.trans_lt hb))
  let K := {r | r ∈ Icc a b ∧ ¬ Strict (F.S.metric r) 0}
  have hprev (r : ℝ) (hr : r ∈ Icc a b) : Strict (F.S.metric r) 0 := by
    by_contra h
    obtain ⟨t,⟨ht,ht'⟩,hmin⟩ :=
      (strict_failure_compact F hb 0).exists_isMinOn (show K.Nonempty from ⟨r,hr,h⟩)
        continuous_id.continuousOn
    have ht0 := ht.2.trans_lt hb
    have hlt : a < t := ht.1.lt_of_ne (by rintro rfl; exact ht' h₀)
    have hbefore (q : ℝ) (hq : q < t) (x : M) : RealPropagation.RicNonneg (F.S.metric q) x := by
      rcases lt_or_ge q a with hqa|hqa
      · exact hn _ hqa x
      have hq' : Strict (F.S.metric q) 0 := by
        by_contra hq'
        exact hq.not_ge (hmin (show q ∈ K from ⟨⟨hqa,hq.le.trans ht.2⟩,hq'⟩))
      exact ((strict_iff.mp hq').weak x).ricci x
    obtain ⟨hh,hhf⟩ := preserve_to (F := F) hlt ht0 hbefore hp hs hs' hf hi
    have hstrict := hh.half_strict hhf hs (hp t ht0)
    exact ht' (hstrict.positive (hhf.mono (half_lt_self hs).le (hp t ht0))
      (half_pos hs) (hp t ht0))
  have hb' (q : ℝ) (hq : q < b) (x : M) : RealPropagation.RicNonneg (F.S.metric q) x := by
    rcases lt_or_ge q a with hqa|hqa
    · exact hn _ hqa x
    exact ((strict_iff.mp (hprev _ ⟨hqa,hq.le⟩)).weak x).ricci x
  rcases hab.eq_or_lt with he|hlt
  · subst b
    exact ⟨hi,hf⟩
  obtain ⟨hh,hfloor⟩ := preserve_to (F := F) hlt hb hb' hp hs hs' hf hi
  have hric (x : M) := ((strict_iff.mp (hprev b ⟨hab,le_rfl⟩)).weak x).ricci x
  have hc := contact_of_interval hb hric hlt (fun q hq =>
    (preserve_to (F := F) hq.1 (hq.2.trans hb) (fun _ h => hb' _ (h.trans hq.2)) hp hs hs' hf hi).1.supports_pinch)
  exact ⟨fun y _ _ hu => hc.strict hh hfloor hs hs'.le (hp b hb y) (hric y) hu,hfloor⟩

end Isotropic.Deform

end Paper
end AncientKRF
end
