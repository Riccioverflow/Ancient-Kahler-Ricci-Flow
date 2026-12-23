import KRFRank.FollowWeight
import KRFRank.SpeedCases

/-! # A fastest nontrivial rotation joins a definite minimum to a definite maximum -/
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
variable [CompactSpace M] [ConnectedSpace M]
variable {hk : IsKahler g J} {t : ℝ} {x : M}
variable {r : ℝ}

omit [CompactSpace M] [ConnectedSpace M] in
theorem WeightPair.bounded (h : WeightPair g p a b) (hp : gradFun g f p = 0)
    (hmax : SpeedBound g f r) : |a| ≤ r ∧ |b| ≤ r := by
  obtain ⟨e,h|h⟩ := h
  · exact max_le_iff.mp (hmax _ _ _ _ hp h)
  exact (max_le_iff.mp (hmax _ _ _ _ hp h)).symm

omit [ConnectedSpace M] in
theorem WeightPair.maximal_sign (h : WeightPair g p a b) (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hpos : PositiveSections g)
    (hb : ∀ y, BKAt g J y) (hp : gradFun g f p = 0) (hb' : b ≠ 0)
    (hlt : |b| < r) (ha : |a| = r) (hmax : SpeedBound g f r) :
    (0 < a → 0 < b) ∧ (a < 0 → b < 0) := by
  obtain ⟨q,c,hq,h',h₁,h₂,_⟩ := h.faster hc hk hs hpos hb hp hb' (hlt.trans_eq ha.symm)
  have hh := (h'.bounded hq hmax).2
  constructor
  · intro h₀
    rw [abs_of_pos h₀] at ha
    exact lt_of_le_of_ne (by linarith only [(h₁ h₀).1,hh,neg_le_abs c,ha]) hb'.symm
  intro h₀
  rw [abs_of_neg h₀] at ha
  exact lt_of_le_of_ne (by linarith only [(h₂ h₀).1,hh,le_abs_self c,ha]) hb'

theorem definite_endpoints (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hpos : PositiveSections g) (hb : ∀ x, BKAt g J x)
    (hf : ∃ x y, f x ≠ f y) (hex : HasSeparated g f) :
    ∃ (x y : M) (u v : ℝ), 0 < u ∧ 0 < v ∧ SpeedBound g f (u+v) ∧
      gradFun g f x = 0 ∧ gradFun g f y = 0 ∧
      WeightPair g x (u+v) u ∧ WeightPair g y (-(u+v)) (-v) ∧
      f x = 2 - 2*(2*u+v) ∧ f y = 2 + 2*(u+2*v) ∧
      y ∈ fixedComponent (action hk f (2*Real.pi/(u+v))) x := by
  obtain ⟨p,e,a,b,hp,hw,_,hm,hA⟩ := fastest hc hk hs hb hf hex
  let r := speed a b
  have hr : 0 < r := hw.speed_pos hk hs hf hp
  have ht : AtSpeed g f r p := ⟨hp,e,a,b,hw,rfl⟩
  obtain ⟨x,y,u,w,hx,hy,_,_,hx₀,hy₀,⟨eₓ,hw₁⟩,⟨eᵧ,hw₂⟩,hu,hu',hw',hw'',h₁,h₂,_,_⟩ :=
    ht.endpoints hc hs hn hb hf hr hm hA
  have hxy : y ∈ fixedComponent (action hk f (2*Real.pi/r)) x := by
    unfold fixedComponent at hx hy ⊢
    rwa [← connectedComponentIn_eq hx]
  have hu₀ : 0 < u :=
    (hw₁.pair.swap.maximal_sign hc hk hs hpos hb hx₀ hu hu' (abs_of_pos hr) hm).1 hr
  have hw₀ : w < 0 :=
    (hw₂.pair.maximal_sign hc hk hs hpos hb hy₀ hw' hw''
      (by rw [abs_neg,abs_of_pos hr]) hm).2 (neg_neg_of_pos hr)
  have he := (hw₁.turn_gap hc hs hx₀ hy₀ hxy hw₂ hr hu hu' hw'').resolve_left
    ((hw₀.trans hu₀).ne')
  rw [abs_of_pos (sub_pos.mpr (hw₀.trans hu₀)),sub_eq_add_neg] at he
  refine ⟨x,y,u,-w,hu₀,neg_pos.mpr hw₀,?_,hx₀,hy₀,?_,?_,?_,?_,?_⟩
  · rw [he]; exact hm
  · rw [he]; exact hw₁.pair.swap
  · rw [he,neg_neg]; exact hw₂.pair
  · linarith only [he,h₁]
  · linarith only [he,h₂]
  rwa [he]

end AncientKRF.Soliton
end
