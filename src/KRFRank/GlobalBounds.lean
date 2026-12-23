import KRFRank.WeightProjection
import KRFRank.ProjectedMinimum
import KRFRank.WeightPair

/-! # Every local minimum and maximum of the soliton potential is global -/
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
variable [CompactSpace M] [ConnectedSpace M]

theorem WeightFrame.minimum_near (h : WeightFrame g p e a b) (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (hn : σ ≠ 0) (ha : 0 ≤ σ*a) (hb : 0 ≤ σ*b) :
    ∀ᶠ q in 𝓝 p, signed σ f q ≤ signed σ f p → f q = f p ∧ gradFun g f q = 0 := by
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  obtain ⟨A,hA⟩ := radial_chart hc p
  obtain ⟨P,hP,hk',hh⟩ := h.projection hs hn ha hb
  exact hA.project_min hk hs hp hP hk' hh

theorem no_pass_signed (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hbk : ∀ x, BKAt g J x) (hn : σ ≠ 0) :
    NoPass (signed σ f : M → ℝ) := by
  intro x
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  obtain ⟨A,hA⟩ := radial_chart hc x
  by_cases hp : gradFun g f x = 0
  · obtain ⟨e,a,b,he⟩ := weight_frame hk (hbk x) finrank_euclideanSpace_fin
    obtain ⟨v,w,hv,h₁,hw,h₂⟩ := he.pair.vectors
    rcases lt_or_ge (σ*a) 0 with ha | ha
    · exact Or.inr (hA.downhill hk hs hp hv h₁ ha)
    rcases lt_or_ge (σ*b) 0 with hb | hb
    · exact Or.inr (hA.downhill hk hs hp hw h₂ hb)
    left
    filter_upwards [he.minimum_near hc hk hs hp hn ha hb] with y hy
    change signed σ f x ≤ signed σ f y
    exact le_of_not_gt fun hy' => hy'.ne (congrArg (σ * ·) (hy hy'.le).1)
  right
  apply hA.regular
  rw [signed_grad]
  exact smul_ne_zero hn hp

theorem WeightPair.global_bound (h : WeightPair g p a b)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hbk : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (hn : σ ≠ 0) (ha : 0 ≤ σ*a) (hb : 0 ≤ σ*b)
    (q : M) : σ * f p ≤ σ * f q := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Eu M
  have hm := no_pass_signed hc hk hs hbk hn
  refine hm.global_min (signed σ f).contMDiff.continuous ?_ q
  have he : ∀ᶠ q in 𝓝 p, signed σ f q ≤ signed σ f p → f q = f p ∧ gradFun g f q = 0 := by
    obtain ⟨e,h|h⟩ := h
    · exact h.minimum_near hc hk hs hp hn ha hb
    exact h.minimum_near hc hk hs hp hn hb ha
  filter_upwards [he] with y hy
  change signed σ f p ≤ signed σ f y
  exact le_of_not_gt fun hy' => hy'.ne (congrArg (σ * ·) (hy hy'.le).1)

theorem WeightPair.unique_bound (h : WeightPair g p a b)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hbk : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (ha : 0 < σ*a) (hb : 0 < σ*b)
    {q : M} (hq : σ * f q ≤ σ * f p) : q = p := by
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Eu M
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  have hn := left_ne_zero_of_mul ha.ne'
  have hm := no_pass_signed hc hk hs hbk hn
  refine hm.unique_min (signed σ f).contMDiff.continuous (x := p) ?_ hq
  obtain ⟨e,h|h⟩ := h
  · have hi := (h.isolated_iff hc hk hs hp).mpr
      ⟨right_ne_zero_of_mul ha.ne',right_ne_zero_of_mul hb.ne'⟩
    filter_upwards [hi,h.minimum_near hc hk hs hp hn ha.le hb.le] with y hy hy'
    exact fun hle => hy (hy' hle).2
  have hi := (h.isolated_iff hc hk hs hp).mpr
    ⟨right_ne_zero_of_mul hb.ne',right_ne_zero_of_mul ha.ne'⟩
  filter_upwards [hi,h.minimum_near hc hk hs hp hn hb.le ha.le] with y hy hy'
  exact fun hle => hy (hy' hle).2

end AncientKRF.Soliton
end
