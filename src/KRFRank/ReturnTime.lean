import KRFRank.UnequalSpeeds

/-! # Largest weight at a point and its associated return time -/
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

def speed (a b : ℝ) := max |a| |b|

def separated (a b : ℝ) : Prop := a ≠ 0 ∧ b ≠ 0 ∧ |a| ≠ |b|

omit [CompactSpace M] [ConnectedSpace M] in
theorem WeightFrame.unique (hw : WeightFrame g p e a b)
    {e' : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)} {a' b' : ℝ}
    (hw' : WeightFrame g p e' a' b') : a = a' ∧ b = b' := by
  have hs : a + b = a' + b' := by linarith only [hw.trace,hw'.trace]
  have hm : a*b = a'*b' := by linarith only [hessianProduct_eq hw,hessianProduct_eq hw']
  have ht : (a-a')*(a-b') = 0 := by
    linear_combination a * hs - hm
  rcases mul_eq_zero.mp ht with ha | ha
  · constructor <;> linarith
  constructor <;> linarith only [ha,hw.ordered,hw'.ordered,hs]

theorem WeightFrame.speed_pos (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hf : ∃ x y, f x ≠ f y) (hp : gradFun g f p = 0) : 0 < speed a b := by
  rcases hw.nontrivial hk hs hp hf with h | h
  · exact lt_max_of_lt_left (abs_pos.mpr h)
  exact lt_max_of_lt_right (abs_pos.mpr h)

omit [ConnectedSpace M] in
theorem WeightFrame.speed_bounds (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) {r : ℝ} (hr : 0 < r)
    (h : (action hk f (2*Real.pi/r) : M → M) = id) :
    (a ≠ 0 → r ≤ |a|) ∧ (b ≠ 0 → r ≤ |b|) := by
  refine ⟨fun ha => hw.speed_bound_left hk hs hp hr ha h,fun hb => ?_⟩
  have h₁ : Weight g p (e 2) b := by simpa using hw.eigen 2
  exact speed_bound hr hb (h₁.angle_of_identity (by simp [hw.orth]) hk hs hp h)

theorem WeightFrame.speed_bound (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hf : ∃ x y, f x ≠ f y)
    (hp : gradFun g f p = 0) {r : ℝ} (hr : 0 < r)
    (h : (action hk f (2*Real.pi/r) : M → M) = id) : r ≤ speed a b := by
  obtain ⟨hl,hu⟩ := hw.speed_bounds hk hs hp hr h
  rcases hw.nontrivial hk hs hp hf with ha | hb
  · exact (hl ha).trans (le_max_left _ _)
  exact (hu hb).trans (le_max_right _ _)

theorem WeightFrame.return_iff (hw : WeightFrame g p e a b)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1) (hf : ∃ x y, f x ≠ f y)
    (hp : gradFun g f p = 0) :
    (action hk f (2*Real.pi/speed a b) : M → M) = id ↔ ¬ separated a b := by
  have hr := hw.speed_pos hk hs hf hp
  constructor
  · rintro h ⟨ha,hb,hab⟩
    obtain ⟨hl,hu⟩ := hw.speed_bounds hk hs hp hr h
    exact hab (((le_max_left _ _).trans (hu hb)).antisymm ((le_max_right _ _).trans (hl ha)))
  intro h
  apply hw.period_of_speed hk hs hp hr
  · by_cases ha : a = 0
    · exact Or.inl ha
    right
    by_cases hb : b = 0
    · simp [speed,hb,abs_nonneg]
    have he : |a| = |b| := Classical.byContradiction fun hn => h ⟨ha,hb,hn⟩
    simp [speed,he]
  by_cases hb : b = 0
  · exact Or.inl hb
  right
  by_cases ha : a = 0
  · simp [speed,ha,abs_nonneg]
  have he : |a| = |b| := Classical.byContradiction fun hn => h ⟨ha,hb,hn⟩
  simp [speed,he]

end AncientKRF.Soliton
end
