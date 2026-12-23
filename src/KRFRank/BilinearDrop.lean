import KRFRank.FrameQuadratic
import Mathlib.Tactic.Linarith

/-! # Uniform decrease from diagonal derivatives of bilinear forms -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF.Soliton
set_option maxHeartbeats 640000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

theorem bilinear_coeffs (Q : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ) :
    frameQuad c (fun i j => Q (Pi.single i 1) (Pi.single j 1)) = Q c c := by
  have hc : ∑ i, c i • (Pi.single i 1 : ι → ℝ) = c := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = Q (∑ i, c i • (Pi.single i 1 : ι → ℝ))
        (∑ i, c i • (Pi.single i 1 : ι → ℝ)) := by
      simp only [frameQuad_apply,map_sum,map_smul,LinearMap.sum_apply,
        LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm]
    _ = _ := by rw [hc]

theorem uniform_bilinear_drop (Q : ℝ → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ)
    (hd : ∀ c, DifferentiableAt ℝ (fun s => Q s c c) 0)
    (hp : ∀ c : ι → ℝ, ‖c‖ = 1 → deriv (fun t => Q t c c) 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ c : ι → ℝ, ‖c‖ = 1 → Q t c c < Q 0 c c := by
  let B := fun s i j => Q s (Pi.single i 1) (Pi.single j 1)
  let D := fun s => -(B s + fun i j => B s j i)
  have hD : DifferentiableAt ℝ D 0 := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    let v : ι → ℝ := Pi.single i 1
    let w : ι → ℝ := Pi.single j 1
    have hh : (fun s => D s i j) =
        fun s => -(Q s (v+w) (v+w) - Q s v v - Q s w w) := by
      funext s
      simp only [D,B,v,w,Pi.neg_apply,Pi.add_apply,map_add,LinearMap.add_apply]
      ring
    rw [hh]
    exact (((hd _).sub (hd _)).sub (hd _)).neg
  have he (s) (c) : frameQuad c (D s) = - (Q s c c + Q s c c) := by
    simp only [D,map_neg,map_add]
    rw [show frameQuad c (fun i j => B s j i) = frameQuad c (B s) by
      rw [frameQuad_apply,Finset.sum_comm,frameQuad_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (c j)]]
    exact congrArg (fun a => -(a+a)) (bilinear_coeffs (Q s) c)
  have hh (c : ι → ℝ) (hc : ‖c‖ = 1) : 0 < deriv (fun t => frameQuad c (D t)) 0 := by
    simp only [he]
    have h' : HasDerivAt (fun t => -(Q t c c + Q t c c))
        (-(deriv (fun t => Q t c c) 0 + deriv (fun t => Q t c c) 0)) 0 :=
      ((hd c).hasDerivAt.add (hd c).hasDerivAt).neg
    rw [h'.deriv]
    exact neg_pos.mpr (add_neg (hp c hc) (hp c hc))
  filter_upwards [uniform_quadratic_rise D hD hh] with t ht
  intro c hc
  have h := ht c hc
  rw [he,he] at h
  linarith


end AncientKRF.Soliton
end
