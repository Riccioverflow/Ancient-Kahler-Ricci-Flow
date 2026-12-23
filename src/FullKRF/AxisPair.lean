import FullKRF.AxisReal

/-! # Positive real sectional curvature controls complex pairs by Bianchi -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

theorem Squares.pair (hs : Squares P) (ha : a ≠ 0) :
    LinearIndependent ℝ ![P a,a] := by
  refine linearIndependent_fin2.mpr ⟨ha,?_⟩
  intro s he
  change s • a = P a at he
  have hh := hs a
  rw [← he,map_smul,← he,smul_smul] at hh
  have hp : 0 < s*s + 1 := by nlinarith
  apply (smul_ne_zero hp.ne' ha)
  rw [add_smul,one_smul,hh,neg_add_cancel]

theorem Compatible.bisec (hp : Compatible T P) (hs : Squares P) (h : Positive T)
    (x y : V) : T x (P x) y (P y) = T x y x y + T x (P y) x (P y) := by
  have hb := h.alg.bianchi x (P x) y (P y)
  rw [h.alg.anti_first y x,
    h.alg.pair_swap x y (P x),hp x y,hp x (P y),hs,neg₂ h.alg,neg_neg] at hb
  linarith

theorem Compatible.strict_bisec (hp : Compatible T P) (hs : Squares P) (h : Positive T)
    (ha : a ≠ 0) (hb : b ≠ 0) : 0 < T a (P a) b (P b) := by
  rw [hp.bisec hs h]
  by_contra! he
  have ha₁ := h.nonneg a b
  have ha₂ := h.nonneg a (P b)
  have ht : T b a b a = 0 := by
    rw [h.alg.anti_first,h.alg.anti_last a b b a]
    linarith
  have ht' : T (P b) a (P b) a = 0 := by
    rw [h.alg.anti_first,h.alg.anti_last a (P b) (P b) a]
    linarith
  obtain ⟨r,hr⟩ := h.multiple ha ht
  obtain ⟨s,hs'⟩ := h.multiple ha ht'
  have hr' : r ≠ 0 := fun he => hb (by rw [← hr,he,zero_smul])
  apply (linearIndependent_fin2.mp (hs.pair hb)).2 (s/r)
  change (s/r) • b = P b
  rw [← hs',← hr,smul_smul,div_mul_cancel₀ _ hr']

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
