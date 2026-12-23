import KRFRank.BisectionPencil

/-! # Even part of the bisectional pencil under a common scaling -/
noncomputable section
namespace AncientKRF.KahlerIdentities
set_option maxHeartbeats 1400000

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {T : V → V → V → V → ℝ} {J : V →ₗ[ℝ] V}
  (h : KahlerIdentities T J)
  (hom : ∀ (a : ℝ) (x y z w : V), T (a • x) y z w = a * T x y z w)

include h hom

theorem scale_pair (u v : V) (t : ℝ) :
    bisec T J (t • u) (t • v) = t^4 * bisec T J u v := by
  rw [h.bisec_smul hom,h.b_symm u (t • v),h.bisec_smul hom,h.b_symm v u]
  ring

theorem scale_vertical (u v a b : V) (t : ℝ) :
    vertical T J (t • u) (t • v) a b = t^2 * vertical T J u v a b := by
  unfold vertical
  rw [h.bisec_smul hom,h.bisec_smul hom,hom,h.pair u (J a) (t • v),hom,h.pair v (J b)]
  ring

theorem scale_pencil (u v a b : V) (t : ℝ) :
    bisec T J (t • u + a) (t • v + b) + bisec T J ((-t) • u + a) ((-t) • v + b) =
    2 * (t^4 * bisec T J u v + bisec T J a b + t^2 * vertical T J u v a b) := by
  have ha : (-t) • u + a = (-1:ℝ) • (t • u - a) := by rw [neg_smul,neg_one_smul]; abel
  have hb : (-t) • v + b = (-1:ℝ) • (t • v - b) := by rw [neg_smul,neg_one_smul]; abel
  rw [ha,hb,h.scale_pair hom _ _ (-1),show (-1:ℝ)^4 = 1 by norm_num,one_mul,
    h.bisection_pencil,h.scale_pair hom,h.scale_vertical hom]

end AncientKRF.KahlerIdentities
end
