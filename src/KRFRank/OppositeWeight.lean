import KRFRank.FixedTime
import KRFRank.TurnSplit
import KRFRank.RadialReturn
import KRFRank.RadialGradient

/-! # Absolute angular speed is preserved along a connecting geodesic -/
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

omit [CompactSpace M] in
theorem Weight.hessian {v : TangentSpace I₄ p} (hv : Weight g p v a)
    (hs : gradientRicciSoliton g f 1) (hu : g.inner p v v = 1) :
    hessFun g f p v v = a := by
  have h := hs p v v
  rw [← inner_ricciSharp,hv,map_smul,smul_apply,smul_eq_mul,hu] at h
  linarith only [h]

theorem Weight.abs_period {v : TangentSpace I₄ p} (hv : Weight g p v a)
    (hk : IsKahler g J) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (ha : a ≠ 0) :
    (mfderiv I₄ I₄ (action hk f T) p v : Eu) = (v:Eu) := by
  obtain ⟨h₁,h₂⟩ := angle_at_period (abs_pos.mpr ha) (c := a) (.inr rfl)
  rw [hv.linearization hk hs hp,h₁,h₂,one_smul,zero_smul,add_zero]

theorem Weight.fixed_bound {v : TangentSpace I₄ p} (hv : Weight g p v a)
    (hs : gradientRicciSoliton g f 1) (hp : gradFun g f p = 0)
    (hu : g.inner p v v = 1) (ha : a ≠ 0) (hr : 0 < r)
    (h : (mfderiv I₄ I₄ (action hk f (2*Real.pi/r)) p v : Eu) = (v:Eu)) :
    r ≤ |a| := by
  apply speed_bound hr ha
  by_contra hn
  exact zero_ne_one ((hv.orthogonal_fixed hs hp h hn).symm.trans hu)

theorem weight_opposite (hcom : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hc : ContMDiff Iᵣ I₄ ∞ γ)
    (hg : IsGeodesic g γ) (hp : gradFun g f (γ 0) = 0)
    (hq : gradFun g f (γ t) = 0) (hD : g.inner (γ 0) (D 0) (D 0) = 1)
    (hD' : g.inner (γ t) (D t) (D t) = 1)
    (h₀ : Weight g (γ 0) (D 0) a) (h₁ : Weight g (γ t) (D t) b)
    (hneg : a*b < 0) : b = -a := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hneg.ne
  have hb : b ≠ 0 := right_ne_zero_of_mul hneg.ne
  have : NeZero (Module.finrank ℝ Eu) := ⟨by simp⟩
  have hf := fixed_from_time hcom (action_isometry hk hs T) hc hg
    (action_fixed hk hp _) (h₀.abs_period hk hs hp ha)
  have hf' := fixed_from_time hcom (action_isometry hk hs (2*Real.pi/|b|)) hc hg
    (action_fixed hk hq _) (h₁.abs_period hk hs hq hb)
  have he : |b| = |a| := le_antisymm
    (h₀.fixed_bound hs hp hD ha (abs_pos.mpr hb) (fixed_velocity hc hf' 0))
    (h₁.fixed_bound hs hq hD' hb (abs_pos.mpr ha) (fixed_velocity hc hf t))
  rcases abs_eq_abs.mp he with he | he
  · rw [he] at hneg
    exact (mul_self_nonneg a).not_gt hneg |>.elim
  exact he

end AncientKRF.Soliton
end
