import KRFRank.RotationAngle

/-! # The transverse weights at the endpoints agree modulo the fast speed -/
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

theorem small_turn {d : ℝ} (hr : 0 < r) (hd : |d| < 2*r)
    (hc : Real.cos (d*(2*Real.pi/r)) = 1) : d = 0 ∨ |d| = r := by
  by_cases hz : d = 0
  · exact Or.inl hz
  right
  have h := speed_bound hr hz hc
  by_contra he
  have hs := lt_of_le_of_ne h (Ne.symm he)
  have h₁ : Real.cos (|d| *(2*Real.pi/r)) = 1 := by
    rcases abs_choice d with h | h
    · rwa [h]
    rwa [h,neg_mul,Real.cos_neg]
  have h₂ : Real.cos ((|d|-r)*(2*Real.pi/r)) = 1 := by
    rw [sub_mul,mul_div_cancel₀ _ hr.ne',Real.cos_sub,h₁,Real.cos_two_pi,Real.sin_two_pi]
    ring
  have h₃ := speed_bound hr (sub_ne_zero.mpr he) h₂
  rw [abs_of_pos (sub_pos.mpr hs)] at h₃
  linarith

theorem WeightFrame.turn_gap {u v : ℝ} (hw : WeightFrame g p e u r)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (hx : gradFun g f x = 0)
    (hC : x ∈ fixedComponent (action hk f (2*Real.pi/r)) p)
    {e' : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x)} (hw' : WeightFrame g x e' (-r) v)
    (hr : 0 < r) (hu : u ≠ 0) (hu' : |u| < r) (hv' : |v| < r) :
    u = v ∨ |u - v| = r := by
  let T := 2*Real.pi/r
  have h₀ : Weight g p (e 0) u := by simpa using hw.eigen 0
  have h : Rotates g J (action hk f T) p (Real.cos (u*T)) (Real.sin (u*T)) :=
    ⟨e 0,by simp [hw.orth],h₀.linearization hk hs hp T⟩
  have h' := h.component hc hk (action_isometry hk hs T) (action_fixed hk hp T) hC
  rcases hw'.angle hs hx h' with he | he
  · have hneg : |(-r)| = r := by rw [abs_neg,abs_of_pos hr]
    obtain ⟨h₁,h₂⟩ := angle_at_period hr (.inr hneg)
    unfold T at he
    rw [Real.cos_sub,h₁,h₂,one_mul,zero_mul,add_zero] at he
    exact ((not_le_of_gt hu') (Soliton.speed_bound hr hu he)).elim
  rw [← sub_mul] at he
  have hd : |v - u| < 2*r := (abs_sub v u).trans_lt (by linarith only [hu',hv'])
  rcases small_turn hr hd he with he | he
  · exact .inl (sub_eq_zero.mp he).symm
  exact .inr ((abs_sub_comm _ _).trans he)

end AncientKRF.Soliton
end
