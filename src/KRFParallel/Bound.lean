import KRFEternal.LocalEquation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local control from the equation

A derivative estimate linear in the unknown gives a bound on a small
closed ball by absorption at a maximum of the norm. In particular no
bound on inverse coordinate metrics is needed for the complex structures.
-/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace AncientKRF.LocalEquation
set_option maxHeartbeats 700000

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
  {f : ι → E → W} {g : E → W}
  {A : ι → E → W →L[ℝ] E →L[ℝ] W} {B : E → W →L[ℝ] E →L[ℝ] W}
  {s : Set E} {x : E}

theorem ball_control {u : E → W} {D : E → W →L[ℝ] E →L[ℝ] W}
    {r C : ℝ} (hr : 0 < r) (hC : 0 < C) (hsmall : C * r ≤ 1 / 2)
    (hd : ∀ z ∈ Metric.closedBall x r, HasFDerivAt u (D z (u z)) z ∧ ‖D z‖ ≤ C) :
    ∀ y ∈ Metric.closedBall x r, ‖u y‖ ≤ 2 * ‖u x‖ := by
  let _ := FiniteDimensional.proper ℝ E
  have hx := Metric.mem_closedBall_self (x := x) hr.le
  have hc : ContinuousOn u (Metric.closedBall x r) :=
    fun z hz => (hd z hz).1.continuousAt.continuousWithinAt
  obtain ⟨w,hw,hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x,hx⟩ hc.norm
  have hmean : ‖u w - u x‖ ≤ C * ‖u w‖ * ‖w - x‖ := by
    apply (convex_closedBall x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := u) (f' := fun z => D z (u z)) (x := x) (y := w)
    · exact fun z hz => (hd z hz).1.hasFDerivWithinAt
    · intro z hz
      exact ((D z).le_opNorm (u z)).trans (mul_le_mul (hd z hz).2 (hmax hz)
        (norm_nonneg _) hC.le)
    · exact hx
    · exact hw
  have hdw : ‖w - x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hhalf : C * ‖u w‖ * ‖w - x‖ ≤ 1 / 2 * ‖u w‖ := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hdw hC.le).trans hsmall) (norm_nonneg _)
  intro y hy
  refine (hmax hy).trans ?_
  change ‖u w‖ ≤ _
  linarith [norm_sub_norm_le (u w) (u x)]

theorem bound_of_equation
    (h : Tendsto (fun i => f i x) l (𝓝 (g x)))
    (ha : Tendsto (fun p : ι × E => A p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (B x)))
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (A p.1 p.2 (f p.1 p.2)) p.2) :
    ∃ C : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, ‖f p.1 p.2‖ ≤ C := by
  let C := ‖B x‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have hb := ha.norm.eventually (ge_mem_nhds (show ‖B x‖ < C from lt_add_one _))
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (hd.and hb)
  obtain ⟨r,hr,hrQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hQ
  let d := min r ((1/2) / C)
  have hdpos : 0 < d := lt_min hr (by positivity)
  have hdsmall : C * d ≤ 1 / 2 := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact min_le_right _ _
  refine ⟨2 * (‖g x‖ + 1), ?_⟩
  filter_upwards [tendsto_fst.eventually hP, tendsto_snd.eventually
    (Metric.closedBall_mem_nhds x hdpos), tendsto_fst.eventually
    (h.norm.eventually (ge_mem_nhds (lt_add_one _)))] with p hp hy hv
  have H (z : E) (hz : z ∈ Metric.closedBall x d) :
      HasFDerivAt (f p.1) (A p.1 z (f p.1 z)) z ∧ ‖A p.1 z‖ ≤ C :=
    @hPQ p.1 hp z (hrQ (Metric.closedBall_subset_closedBall (min_le_left _ _) hz))
  exact (ball_control (D := A p.1) hdpos hC hdsmall H p.2 hy).trans
    (mul_le_mul_of_nonneg_left hv (by norm_num))

theorem smooth_of_equation [l.NeBot] (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    (hfg : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hA : ∀ x ∈ s, Tendsto (fun p : ι × E => A p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (B x)))
    (hd : ∀ x ∈ s, ∀ᶠ p in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (A p.1 p.2 (f p.1 p.2)) p.2) :
    ContDiffOn ℝ ∞ g s ∧ ∀ x ∈ s, HasFDerivAt g (B x (g x)) x :=
  smooth_limit hs hB hfg hA
    (fun x hx => bound_of_equation (f := f) (A := A) (g := g) (B := B)
      (hfg x hx) (hA x hx) (hd x hx)) hd

end AncientKRF.LocalEquation
