import KRFRank.OppositeWeight
import KRFRank.WeightPair

/-! # The endpoint of a geodesic in a weight direction with nontrivial normal rotation -/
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
variable [CompactSpace M]
variable {hk : IsKahler g J} {t : ℝ} {x : M}
variable {r : ℝ}
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
local notation "D" => velocity (I := I₄) γ
local notation "T" => (2*Real.pi/|a|)

theorem return_weights (hcom : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hpos : PositiveSections g) (hb : ∀ y, BKAt g J y)
    (hc : ContMDiff Iᵣ I₄ ∞ γ) (hg : IsGeodesic g γ) (hp : gradFun g f (γ 0) = 0)
    (hD : g.inner (γ 0) (D 0) (D 0) = 1) (hv : Weight g (γ 0) (D 0) a)
    {w : TangentSpace I₄ (γ 0)} (hu : g.inner (γ 0) w w = 1) (hw : Weight g (γ 0) w b)
    (ha : a ≠ 0) (hn : Real.cos (b*T) ≠ 1)
    (hh : ∀ t, action hk f T (γ t) = γ t) :
    ∃ t > 0, ∃ c, gradFun g f (γ t) = 0 ∧ WeightPair g (γ t) (-a) c ∧
      0 < a * (b-c) ∧ |a| ≤ |b-c| ∧ Real.cos ((b-c)*T) = 1 := by
  have hne : a ≠ b := by
    rintro rfl
    exact hn (angle_at_period (abs_pos.mpr ha) (.inr rfl)).1
  have ho := hv.orthogonal hw hne
  have hj := hv.orthogonal (hw.rotate hk) hne
  have hr (t : ℝ) (ht : 0 < t) : gradFun g f (γ t) = slopeOn g f γ t • D t := by
    obtain ⟨U,h₀,hU,hJ⟩ := segment_line hk hc ht w
    subst w
    exact grad_radial hs finrank_euclideanSpace_fin hc hg hp hh hD hU hJ hw hn hu ho hj
      (right_mem_Icc.mpr ht.le)
  have hw₀ : 0 < a * bendOn g f γ 0 := by
    rw [bendOn,hv.hessian hs hD]
    exact mul_self_pos.mpr ha
  obtain ⟨t,ht,hq,hneg,hz⟩ := radial_return hk hs hpos hc hg hp hD hr hw₀
  have ht' := right_mem_Icc.mpr ht.le
  obtain ⟨U,h₀,hU,hJ⟩ := segment_line hk hc ht w
  subst w
  have hdrop := transverse_drop hk hs hpos hc hg hD hr ht hz hU hJ hu ho hj
  have hV : ParallelSegment g γ D t := fun s _ => velocity_stationary hc hg s
  have hD' := (hV.inner hV hc ht').trans hD
  have hU' := (hU.inner hU hc ht').trans hu
  obtain ⟨e,d₀,c₀,he⟩ := weight_frame hk (hb (γ t)) finrank_euclideanSpace_fin
  obtain ⟨d,c,hpair,hd,hc',_,he'⟩ := he.turn_split hs hq hn hD' hU'
    (fixed_velocity hc hh t) (normal_turn hs hc hp hh hU hJ hw ht').1
  rw [bendOn,hd.hessian hs hD'] at hneg
  have hd' := weight_opposite hcom hk hs hc hg hp hq hD hD' hv hd hneg
  rw [hc'.hessian hs hU',hw.hessian hs hu] at hdrop
  have hlt : 0 < a * (b-c) := by linarith only [hdrop]
  have heq : Real.cos ((b-c)*T) = 1 := by
    rw [sub_mul,← neg_sub (c*T) (b*T),Real.cos_neg]
    exact he'
  refine ⟨t,ht,c,hq,?_,hlt,speed_bound (abs_pos.mpr ha) (right_ne_zero_of_mul hlt.ne') heq,heq⟩
  rw [← hd']
  rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he.pair
  exact he.pair.swap

end AncientKRF.Soliton
end
