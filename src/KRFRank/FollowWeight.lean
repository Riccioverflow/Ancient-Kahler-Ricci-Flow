import KRFRank.ReturnWeights

/-! # The change of both weights along a nontrivial return direction -/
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

theorem WeightPair.follow (h : WeightPair g p a b) (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hpos : PositiveSections g)
    (hb : ∀ y, BKAt g J y) (hp : gradFun g f p = 0)
    (ha : a ≠ 0) (hn : Real.cos (b*T) ≠ 1) :
    ∃ (q : M) (c : ℝ), gradFun g f q = 0 ∧ WeightPair g q (-a) c ∧
      0 < a * (b-c) ∧ |a| ≤ |b-c| ∧ Real.cos ((b-c)*T) = 1 ∧
      q ∈ fixedComponent (action hk f T) p := by
  obtain ⟨v,w,hv,h₁,hw,h₂⟩ := h.vectors
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  obtain ⟨γ,hγ,hg,h₀,hD,hh⟩ := fixed_geodesic hc (action hk f T)
    (action_isometry hk hs T) (action_fixed hk hp _) v (hv.abs_period hk hs hp ha)
  subst p
  have hd : velocity (I := I₄) γ 0 = v := hD
  subst v
  obtain ⟨s,_,c,hq,he,hsign,hl,ht⟩ :=
    return_weights hc hk hs hpos hb hγ hg hp h₁ hv h₂ hw ha hn hh
  exact ⟨γ s,c,hq,he,hsign,hl,ht,
    fixed_path (fixed_mem (action_fixed hk hp T)) hγ.continuous rfl hh s⟩

theorem transverse_sign {a b c : ℝ} (hs : 0 < a * (b-c)) (hl : |a| ≤ |b-c|)
    (hb : |b| < |a|) :
    (0 < a → c ≤ b-a ∧ c < 0) ∧ (a < 0 → b-a ≤ c ∧ 0 < c) := by
  constructor
  · intro ha
    have h := pos_of_mul_pos_right hs ha.le
    rw [abs_of_pos h,abs_of_pos ha] at hl
    rw [abs_of_pos ha] at hb
    constructor <;> linarith only [hl,le_abs_self b,hb]
  intro ha
  have h : b-c < 0 := lt_of_not_ge fun h => hs.not_ge (mul_nonpos_of_nonpos_of_nonneg ha.le h)
  rw [abs_of_neg h,abs_of_neg ha] at hl
  rw [abs_of_neg ha] at hb
  constructor <;> linarith only [hl,neg_le_abs b,hb]

theorem WeightPair.faster (h : WeightPair g p a b) (hc : RiemannianMetricComplete g)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hpos : PositiveSections g)
    (hb : ∀ y, BKAt g J y) (hp : gradFun g f p = 0) (hb' : b ≠ 0) (hlt : |b| < |a|) :
    ∃ (q : M) (c : ℝ), gradFun g f q = 0 ∧ WeightPair g q (-a) c ∧
      (0 < a → c ≤ b-a ∧ c < 0) ∧ (a < 0 → b-a ≤ c ∧ 0 < c) ∧
      Real.cos ((b-c)*T) = 1 := by
  have h₁ := (abs_nonneg _).trans_lt hlt
  have hn : Real.cos (b*T) ≠ 1 := fun he => hlt.not_ge (speed_bound h₁ hb' he)
  obtain ⟨q,c,hq,h',hs',hl,he,_⟩ := h.follow hc hk hs hpos hb hp (abs_pos.mp h₁) hn
  obtain ⟨h₂,h₃⟩ := transverse_sign hs' hl hlt
  exact ⟨q,c,hq,h',h₂,h₃,he⟩

end AncientKRF.Soliton
end
