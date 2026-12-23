import KRFRank.WeightPeriod
import KRFRank.SolitonPair

/-! # Critical points with equal absolute rotation weights -/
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

def EqualSpeeds (g : SmoothRiemannianMetric I₄ M) (p : M) : Prop :=
  ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a b : ℝ),
    WeightFrame g p e a b ∧ |a| = |b|

theorem EqualSpeeds.period (h : EqualSpeeds g p) (hs : gradientRicciSoliton g f 1)
    (hn : hamiltonNormalized g f 1) (hk : IsKahler g J)
    (hf : ∃ x y, f x ≠ f y) (hp : gradFun g f p = 0) :
    hessianProduct g p ≠ 0 ∧
    ∃ r > (0 : ℝ), (action hk f (2*Real.pi/r) : M → M) = id ∧
      (∀ s > (0 : ℝ), (action hk f (2*Real.pi/s) : M → M) = id → s ≤ r) ∧
      (f p = 2 - 4*r ∨ f p = 2 ∨ f p = 2 + 4*r) := by
  obtain ⟨e,a,b,hw,he⟩ := h
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,abs_zero,eq_comm,abs_eq_zero] at he
    exact (hw.nontrivial hk hs hp hf).elim (fun h => h hz) (fun h => h he)
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,abs_zero,abs_eq_zero] at he
    exact ha he
  have hr := abs_pos.mpr ha
  refine ⟨?_,|a|,hr,hw.period_of_speed hk hs hp hr (.inr rfl) (.inr he.symm),
    fun _ h₁ h₂ => hw.speed_bound_left hk hs hp h₁ ha h₂,?_⟩
  · rw [hessianProduct_eq hw]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hb
  have hv := hw.value hn hp
  rcases (abs_eq (abs_nonneg a)).mp he.symm with h₁ | h₁ <;>
    rcases (abs_eq (abs_nonneg a)).mp (rfl : |a| = |a|) with h₂ | h₂
  · left; linarith only [hv,h₁,h₂]
  · right; left; linarith only [hv,h₁,h₂]
  · right; left; linarith only [hv,h₁,h₂]
  · right; right; linarith only [hv,h₁,h₂]

end AncientKRF.Soliton
end
