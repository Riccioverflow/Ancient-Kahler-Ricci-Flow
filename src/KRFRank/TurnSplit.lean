import KRFRank.TurnGap

/-! # Ordered and unordered weights recovered from the return differential -/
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

omit [CompactSpace M] in
theorem WeightFrame.of_components (hw : WeightFrame g p e a b) {v : TangentSpace I₄ p}
    (h : ∀ i, g.inner p v (e i) ≠ 0 → (if i.val < 2 then a else b) = r) :
    Weight g p v r := by
  apply inner_ext_at g p
  intro w
  have he (i : Fin 4) : g.inner p (ricciSharp g p v) (e i) =
      g.inner p ((1/2 - r) • v) (e i) := by
    rw [inner_ricciSharp,ricciTensor_symm,← inner_ricciSharp,hw.eigen i,
      map_smul,smul_apply,smul_eq_mul,map_smul,smul_apply,smul_eq_mul,g.symm p (e i) v]
    by_cases hn : g.inner p v (e i) = 0
    · rw [hn,mul_zero,mul_zero]
    rw [h i hn]
  rw [← e.sum_repr w]
  simp only [map_sum,map_smul,he]

theorem different_angle {x θ : ℝ} (he : Real.cos (x - θ) = 1)
    (hn : Real.cos θ ≠ 1) : Real.cos x ≠ 1 := by
  intro h
  have hsin := Real.sin_sq_add_cos_sq x
  rw [h] at hsin
  have hz : Real.sin x = 0 := by nlinarith only [hsin]
  rw [Real.cos_sub,h,hz,one_mul,zero_mul,add_zero] at he
  exact hn he

theorem WeightFrame.turn_split (h : WeightFrame g p e a b) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) {θ : ℝ} (hn : Real.cos θ ≠ 1)
    {v w : TangentSpace I₄ p} (hv : g.inner p v v = 1) (hw : g.inner p w w = 1)
    (h₁ : spin (E := Eu) hk f p t v = (v:Eu))
    (h₂ : spin (E := Eu) hk f p t w = Real.cos θ • (w:Eu) + Real.sin θ • (J p w : Eu)) :
    ∃ d c : ℝ, ((a = d ∧ b = c) ∨ (b = d ∧ a = c)) ∧
      Weight g p v d ∧ Weight g p w c ∧ Real.cos (d*t) = 1 ∧ Real.cos (c*t - θ) = 1 := by
  have h₀ : spin (E := Eu) hk f p t v =
      Real.cos 0 • (v:Eu) + Real.sin 0 • (J p v : Eu) := by
    rw [h₁,Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]
  have hd : Real.cos (a*t) = 1 ∨ Real.cos (b*t) = 1 := by
    simpa only [sub_zero] using h.angle (hk := hk) (t := t) (θ := 0) hs hp ⟨v,hv,h₀⟩
  have hc := h.angle (hk := hk) (t := t) (θ := θ) hs hp ⟨w,hw,h₂⟩
  have hl (i) (hi : g.inner p v (e i) ≠ 0) :
      Real.cos ((if i.val < 2 then a else b)*t) = 1 := by
    simpa only [sub_zero] using
      (h.eigen i).angle_agree (hk := hk) (t := t) (θ := 0) hs hp h₀ hi
  have hr (i) (hi : g.inner p w (e i) ≠ 0) :
      Real.cos ((if i.val < 2 then a else b)*t) ≠ 1 :=
    different_angle ((h.eigen i).angle_agree (hk := hk) (t := t) (θ := θ) hs hp h₂ hi) hn
  rcases hd with ha | hb
  · have hc' := hc.resolve_left (fun he => different_angle he hn ha)
    refine ⟨a,b,.inl ⟨rfl,rfl⟩,h.of_components ?_,h.of_components ?_,ha,hc'⟩
    · intro i hi
      have hh := hl i hi
      split_ifs at hh ⊢ <;> first | rfl | exact (different_angle hc' hn hh).elim
    intro i hi
    have hh := hr i hi
    split_ifs at hh ⊢ <;> first | rfl | exact (hh ha).elim
  have hc' := hc.resolve_right (fun he => different_angle he hn hb)
  refine ⟨b,a,.inr ⟨rfl,rfl⟩,h.of_components ?_,h.of_components ?_,hb,hc'⟩
  · intro i hi
    have hh := hl i hi
    split_ifs at hh ⊢ <;> first | rfl | exact (different_angle hc' hn hh).elim
  intro i hi
  have hh := hr i hi
  split_ifs at hh ⊢ <;> first | rfl | exact (hh hb).elim

end AncientKRF.Soliton
end
