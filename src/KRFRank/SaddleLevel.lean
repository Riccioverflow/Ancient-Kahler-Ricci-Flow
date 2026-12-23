import KRFRank.Poles
import KRFRank.ExhaustSum

/-! # All saddle points must lie on one level -/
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
variable {x y : M} {u v : ℝ}

theorem saddle_balance {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : a < 0) (hb : 0 < b) (h : (-a)*b ≤ u*v) :
    1 / (8*(u+v)*u) + 1 / (8*(-(u+v))*(-v)) + 1 / (8*a*b) ≤ 0 := by
  have hr := add_pos hu hv
  have he : 1 / (8*(u+v)*u) + 1 / (8*(-(u+v))*(-v)) = 1 / (8*(u*v)) := by
    field_simp
    ring
  rw [he,← sub_neg_eq_add,← div_neg,show -(8*a*b) = 8*((-a)*b) by ring,sub_nonpos]
  exact one_div_le_one_div_of_le (by have := neg_pos.mpr ha; positivity)
    (mul_le_mul_of_nonneg_left h (by norm_num))

variable [CompactSpace M] [ConnectedSpace M]

theorem Poles.saddle_bound (h : Poles g f x y u v)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hpos : PositiveSections g) (hb : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (hw : WeightPair g p a b)
    (ha : a < 0) (hb' : 0 < b) (hne : f p ≠ 2) : (-a)*b ≤ u*v := by
  have hu := h.left
  have hv := h.right
  have hd : |a| ≠ |b| := by
    rw [abs_of_neg ha,abs_of_pos hb']
    exact fun he => hne (by linarith only [he,hw.value hn hp])
  rcases lt_or_gt_of_ne hd with he | he
  · obtain ⟨q,c,hq,hq',hl,_,_⟩ := hw.swap.faster hc hk hs hpos hb hp ha.ne he
    obtain ⟨hle,hneg⟩ := hl hb'
    have heq := (h.definite hc hk hs hb hq hq').2 (neg_nonpos.mpr hb'.le) hneg.le
    rw [heq] at hq'
    rcases hq'.unique h.weights₂ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · linarith only [hu,ha,hle,h₁,h₂]
    have hbv : b = v := by linarith only [h₁]
    rw [hbv]
    exact mul_le_mul_of_nonneg_right (by linarith only [hle,h₁,h₂]) hv.le
  obtain ⟨q,c,hq,hq',_,hl,_⟩ := hw.faster hc hk hs hpos hb hp hb'.ne' he
  obtain ⟨hle,hpos'⟩ := hl ha
  have heq := (h.definite hc hk hs hb hq hq').1 (neg_nonneg.mpr ha.le) hpos'.le
  rw [heq] at hq'
  rcases hq'.unique h.weights₁ with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · linarith only [hv,hb',hle,h₁,h₂]
  rw [h₁]
  exact mul_le_mul_of_nonneg_left (by linarith only [hle,h₁,h₂]) hu.le

theorem Poles.saddle_value (h : Poles g f x y u v)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hpos : PositiveSections g) (hb : ∀ x, BKAt g J x) {S : Finset M}
    (hS : IsCriticalList g f S) :
    ∃ t : ℝ, ∀ p ∈ S, p ≠ x → p ≠ y → f p = t := by
  have hz : ∑ p ∈ S, (1:ℝ) / hessianProduct g p = 0 := by
    simpa only [criticalSum,pow_zero] using hS.constant_test hs hn hk hb
  refine common_value (hS.2 _ h.crit₁) (hS.2 _ h.crit₂) h.distinct hz ?_ ?_
  · intro p hp hx hy
    obtain ⟨a,b,hw,ha,hb'⟩ := h.saddle hc hk hs hb (hS.1 p hp).1 hx hy
    rw [hw.product]
    exact div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num) ha) hb')
  intro p hp hx hy he
  have hp' := (hS.1 p hp).1
  obtain ⟨a,b,hw,ha,hb'⟩ := h.saddle hc hk hs hb hp' hx hy
  rw [h.weights₁.product,h.weights₂.product,hw.product]
  exact saddle_balance h.left h.right ha hb' (h.saddle_bound hc hk hs hn hpos hb hp' hw ha hb' he)

end AncientKRF.Soliton
end
