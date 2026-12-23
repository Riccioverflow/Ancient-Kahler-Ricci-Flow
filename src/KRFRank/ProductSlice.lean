import KRFRank.NullTransport
import KRFRank.ScalarCriterion

/-! # The curvature splitting on every earlier compact slice -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


open TwoPlanes


theorem AncientFlow.KappaSolution.product_slice_four [CompactSpace M] (h : F.KappaSolution J κ)
    (hd : n = 4) {b : ℝ} (hb : b < 0) {p : M}
    (hp : ∃ e, ProductAt (F.S.metric b) J p e) {t : ℝ} (ht : t ≤ b) :
    ProductSlice (F.S.metric t) J := by
  let g := F.S.metric t
  have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  have hn := ht.trans_lt hb
  have hf := h.product_past_four hd hb hp t ht
  refine ⟨hm,h.kahler t hn.le,h.bk t hn.le,?_,fun x => ?_⟩
  case refine_2 =>
    obtain ⟨e,he⟩ := hf x
    exact ⟨e,he,h.mixed_of_product_four hd hn he⟩
  let L := fun x => density g x / (4 * metricScalarAt g x)
  have hc (x) : 0 < metricScalarAt g x ∧ 0 < L x ∧
      ∀ v : TangentSpace (𝓡 n) x, L x * g.inner x v v ≤ ricciTensor g x v v := by
    obtain ⟨e,he⟩ := hf x
    have hpos (i : Fin 4) : 0 < eigen g J x e i := by
      have hh := he.diagonal hm i i
      simp [metricRicciAt_apply_eq_ricciTensor] at hh
      have hi : e i ≠ 0 := fun heq => by
        have he' := he.orth i i
        simp [heq] at he'
      exact hh ▸ h.compact_ricci_positive t hn.le x _ hi
    have ha : 0 < hol g J x (e 0) := hpos 0
    have hd' : 0 < hol g J x (e 2) := hpos 2
    have he' : ProductAt g J x e := he
    have hs : 0 < metricScalarAt g x := by rw [he'.scalar hm]; positivity
    have hl : L x = 8 * hol g J x (e 0) * hol g J x (e 2) /
        (4 * (2 * (hol g J x (e 0) + hol g J x (e 2)))) := by
      unfold L
      rw [he'.density_eq hm,he'.scalar hm]
    refine ⟨hs,div_pos (he'.density_pos hm (h.compact_ricci_positive t hn.le x)) (by positivity),?_⟩
    intro v
    have hlo : L x ≤ hol g J x (e 0) := by
      rw [hl]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (hol g J x (e 0))]
    have hhi : L x ≤ hol g J x (e 2) := by
      rw [hl]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [sq_nonneg (hol g J x (e 2))]
    have hz (a b : Fin 4) : 0 ≤ part g x (e a) (e b) v v :=
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [he'.toAdapted.inner hm,he'.ricci_diag hm,mul_add,mul_comm (L x),mul_comm (L x)]
    exact add_le_add (mul_le_mul_of_nonneg_left hlo (hz 0 1)) (mul_le_mul_of_nonneg_left hhi (hz 2 3))
  have hs : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  have hv : Continuous (density g) :=
    (hs.pow 2).sub (continuous_const.mul (Connection.MetricTrace.normSq0S_smooth g (metricRicci g)).continuous)
  have hL : ContinuousOn L univ :=
    hv.continuousOn.div (continuousOn_const.mul hs.continuousOn) fun x _ => (mul_pos (by norm_num : (0:ℝ) < 4) (hc x).1).ne'
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set M).Nonempty) hL
  refine ⟨L y,(hc y).2.1,fun x v => le_trans (mul_le_mul_of_nonneg_right
    (hy (mem_univ x)) ?_) ((hc x).2.2 v)⟩
  by_cases hz : v = 0
  · simp [hz]
  exact (g.pos x v hz).le

end AncientKRF
end
