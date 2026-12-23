import FullKRF.AxisReal

/-! # Squares of compatible endomorphisms cannot be positive in dimension at least three -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
namespace AncientKRF.Paper.Isotropic
namespace ComplexStructure
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V} {a b : V} {r : ℝ}

theorem Compatible.twice (hp : Compatible T P) (h : Positive T)
    (hs : ∀ x, P (P x) = r • x) (x y u v : V) :
    T (P x) (P y) u v = -(r*T x y u v) := by
  rw [h.alg.anti_first,hp y,hs,h.alg.anti_first y,h.alg.smul_left,neg_neg]

theorem Compatible.nonpos (hp : Compatible T P) (h : Positive T)
    [FiniteDimensional ℝ V] (hd : 3 ≤ Module.finrank ℝ V)
    (hs : ∀ x, P (P x) = r • x) : r ≤ 0 := by
  by_contra! hr
  let L : Module.End ℝ V := P + Real.sqrt r • 1
  have he (x : V) : L x = P x + Real.sqrt r • x := rfl
  have hk (x : V) (hx : x ∈ LinearMap.ker L) : P x = -(Real.sqrt r) • x := by
    rw [neg_smul,eq_neg_iff_add_eq_zero,← he]
    exact hx
  have hi : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
    apply h.small
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have hz (u v : V) : T (L x) (L y) u v = 0 := by
      rw [he,he,h.alg.add_left,h.alg.smul_left,h.alg.add_two,h.alg.add_two,
        hp.twice h hs,h.alg.anti_first (P x) (_ • _),h.alg.smul_left,
        h.alg.anti_first x (_ • _),h.alg.smul_left,
        h.alg.anti_first y (P x),h.alg.anti_first y x,hp x y]
      linear_combination (T x y u v) * Real.sq_sqrt hr.le
    exact hz _ _
  have hj : Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
    apply h.small
    intro x hx y hy
    have hh := hp x y x y
    rw [hk x hx,hk y hy,h.alg.smul_left,h.alg.anti_first x (_ • _),h.alg.smul_left,
      h.alg.anti_first y x] at hh
    apply (mul_eq_zero.mp (show Real.sqrt r * T x y x y = 0 by linarith)).resolve_left
    exact (Real.sqrt_pos.mpr hr).ne'
  have := LinearMap.finrank_range_add_finrank_ker L
  omega

end ComplexStructure
end AncientKRF.Paper.Isotropic
end
