import KRFRank.GlobalBounds
import KRFRank.DefiniteEndpoints

/-! # A separated pair of speeds forces precisely two extrema and isolated saddles -/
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

structure Poles (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄,M;ℝ⟯)
    (x y : M) (u v : ℝ) : Prop where
  left : 0 < u
  right : 0 < v
  crit₁ : gradFun g f x = 0
  crit₂ : gradFun g f y = 0
  weights₁ : WeightPair g x (u+v) u
  weights₂ : WeightPair g y (-(u+v)) (-v)
  value₁ : f x = 2 - 2*(2*u+v)
  value₂ : f y = 2 + 2*(u+2*v)
  minimum : ∀ z, f z ≤ f x → z = x
  maximum : ∀ z, f y ≤ f z → z = y

theorem Poles.distinct (h : Poles g f x y u v) : x ≠ y := by
  intro he
  have hh := congrArg f he
  linarith only [h.value₁,h.value₂,h.left,h.right,hh]

variable [CompactSpace M] [ConnectedSpace M]

theorem poles_of_separated (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hpos : PositiveSections g) (hb : ∀ x, BKAt g J x)
    (hf : ∃ x y, f x ≠ f y) (hex : HasSeparated g f) :
    ∃ x y u v, Poles g f x y u v := by
  obtain ⟨x,y,u,v,hu,hv,_,hx,hy,h₁,h₂,h₃,h₄,_⟩ := definite_endpoints hc hk hs hn hpos hb hf hex
  refine ⟨x,y,u,v,hu,hv,hx,hy,h₁,h₂,h₃,h₄,fun z hz => ?_,fun z hz => ?_⟩
  · exact h₁.unique_bound (σ := 1) hc hk hs hb hx (by positivity) (by positivity) (by linarith)
  exact h₂.unique_bound (σ := -1) hc hk hs hb hy (by linarith) (by linarith) (by linarith)

theorem Poles.definite (h : Poles g f x y u v)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (hw : WeightPair g p a b) :
    (0 ≤ a → 0 ≤ b → p = x) ∧ (a ≤ 0 → b ≤ 0 → p = y) := by
  constructor
  · intro ha hb'
    apply h.minimum
    have he := hw.global_bound (σ := 1) hc hk hs hb hp one_ne_zero
      (by simpa using ha) (by simpa using hb') x
    simpa using he
  intro ha hb'
  apply h.maximum
  have he := hw.global_bound (σ := -1) hc hk hs hb hp (by norm_num)
    (by linarith) (by linarith) y
  linarith only [he]

theorem Poles.saddle (h : Poles g f x y u v)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (hx : p ≠ x) (hy : p ≠ y) :
    ∃ a b, WeightPair g p a b ∧ a < 0 ∧ 0 < b := by
  obtain ⟨e,a,b,hw⟩ := weight_frame hk (hb p) finrank_euclideanSpace_fin
  have hh := h.definite hc hk hs hb hp hw.pair
  exact ⟨a,b,hw.pair,lt_of_not_ge fun ha => hx (hh.1 ha (ha.trans hw.ordered)),
    lt_of_not_ge fun hb' => hy (hh.2 (hw.ordered.trans hb') hb')⟩

theorem Poles.list (h : Poles g f x y u v)
    (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hb : ∀ x, BKAt g J x) :
    ∃ S, IsCriticalList g f S := by
  apply critical_list hc hk hs hb
  intro p hp
  have hu := h.left
  have hv := h.right
  by_cases hx : p = x
  · rw [hx,h.weights₁.product]
    positivity
  by_cases hy : p = y
  · rw [hy,h.weights₂.product]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.mpr (add_pos hu hv).ne'))
      (neg_ne_zero.mpr hv.ne')
  obtain ⟨a,b,hw,ha,hb'⟩ := h.saddle hc hk hs hb hp hx hy
  rw [hw.product]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha.ne) hb'.ne'

end AncientKRF.Soliton
end
