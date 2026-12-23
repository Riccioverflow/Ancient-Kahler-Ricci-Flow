import KRFRank.DefiniteTransverse
import KRFRank.MinimumComparison
import KRFRank.CommonSpeed

/-! # Local control by the negative Hessian product at a degenerate critical point -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {σ : ℝ}
variable {r : ℝ}

theorem sqField_value (hn : hamiltonNormalized g f 1) (x : M) :
    sqField g f x = gradSq g f x := by
  have hh := hn x
  change metricScalarAt g x + gradSq g f x = 1 * f x at hh
  change f x - metricScalarAt g x = _
  linarith only [hh]

theorem sqField_zero (hn : hamiltonNormalized g f 1) (hp : gradFun g f p = 0) :
    sqField g f p = 0 := by
  rw [sqField_value hn]
  change g.inner p (gradFun g f p) (gradFun g f p) = 0
  rw [hp,map_zero]

variable [CompactSpace M] [ConnectedSpace M]

theorem CommonSpeed.degenerate_iff (h : CommonSpeed g f r) (hr : 0 < r)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hf : ∃ x y, f x ≠ f y) (hb : BKAt g J p) (hp : gradFun g f p = 0) :
    hessianProduct g p = 0 ↔ |f p - 2| = 2*r := by
  rcases h.levels hr hk hs hn hf hb hp with ⟨hz,he⟩|⟨hz,he⟩|⟨hz,he⟩
  · exact iff_of_true hz he
  · rw [hz,he]
    exact iff_of_false (by positivity) (by linarith)
  rw [hz,he,sub_self,abs_zero]
  exact iff_of_false (by exact neg_ne_zero.mpr (by positivity)) (by linarith)

theorem CommonSpeed.negative_product (h : CommonSpeed g f r) (hr : 0 < r)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hb : ∀ x, BKAt g J x) (hpos : PositiveSections g) (hf : ∃ x y, f x ≠ f y)
    (hp : gradFun g f p = 0) (hz : hessianProduct g p = 0) :
    ∃ c > (0:ℝ), ∀ᶠ x in 𝓝 p, c * (f x - metricScalarAt g x) ≤ -hessianProduct g x := by
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  have hh : ∃ a : ℝ, WeightPair g p a 0 ∧ a ≠ 0 := by
    obtain ⟨e,a,b,he⟩ := weight_frame hk (hb p) finrank_euclideanSpace_fin
    have ht := he.nontrivial hk hs hp hf
    have hz' := hz
    rw [he.pair.product] at hz'
    rcases mul_eq_zero.mp hz' with hl|rfl
    · have ha := (mul_eq_zero.mp hl).resolve_left (by norm_num)
      subst a
      exact ⟨b,he.pair.swap,ht.resolve_left (by simp)⟩
    exact ⟨a,he.pair,ht.resolve_right (by simp)⟩
  obtain ⟨a,ha,ha'⟩ := hh
  obtain ⟨P,hid,hk',hP⟩ := ha.rank_two_projection ha'
  obtain ⟨A,hA⟩ := radial_chart hc p
  have hG := sqField_zero hn hp
  have hZ : negProduct g p = 0 := neg_eq_zero.mpr hz
  obtain ⟨c,hc',hle⟩ := minimum_comparison (hA.smooth_two (negProduct g))
    (hA.smooth_two (sqField g f)) hid (by
      have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa using (P.continuous.continuousAt (x := 0)).tendsto
      filter_upwards [ht.eventually hA.smooth] with u hu
      obtain ⟨hq,hv⟩ := hA.kernel_ray hk hs hp (hk' u)
      have hzq := (h.degenerate_iff hr hk hs hn hf (hb _) hq).mpr
        (by rw [hv]; exact (h.degenerate_iff hr hk hs hn hf (hb _) hp).mp hz)
      obtain ⟨B,hB⟩ := radial_chart hc (A (P u))
      obtain ⟨h₁,h₂⟩ := hB.critical_pair hk hs hb hq hzq
      simp only [Function.comp_apply,hA.center,hZ,hG]
      exact ⟨neg_eq_zero.mpr hzq,chart_critical (g := g) (f := negProduct g) hu h₁,
        sqField_zero hn hq,chart_critical (g := g) (f := sqField g f) hu h₂⟩)
    (fun v hv hv' => (hA.transverse hk hs hb hpos hp ha ha' (hP v hv) hv').1.trans_eq
      (hA.second _ _).symm)
  refine ⟨c,hc',?_⟩
  filter_upwards [hA.images _ hle] with x hx
  obtain ⟨v,hv,rfl⟩ := hx
  simp only [Function.comp_apply,hA.center,hG,hZ,sub_zero] at hv
  exact hv

end AncientKRF.Soliton
end
