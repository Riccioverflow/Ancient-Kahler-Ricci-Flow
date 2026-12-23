import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A local regularity criterion for limits of parallel fields

In a trivialization the parallel equation has the form Df = A f.
The result below only needs pointwise convergence of the sections.
The local hypotheses allow the domains to exhaust the chart.

Applying this criterion to the endomorphism field in Fiber.lean still
requires the geometric estimates in NEXT.md.
-/
noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace AncientKRF.LocalEquation
set_option maxHeartbeats 700000

variable {ι E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ι}
  {f : ι → E → W} {g : E → W}
  {A : ι → E → W →L[ℝ] E →L[ℝ] W} {B : E → W →L[ℝ] E →L[ℝ] W}
  {s : Set E} {x : E}

/-- Pointwise convergence at x plus a common derivative bound near x
implies convergence even when the evaluation point moves toward x. -/
theorem joint {D : ι → E → E →L[ℝ] W}
    (h : Tendsto (fun i => f i x) l (𝓝 (g x)))
    {C : ℝ} (hd : ∀ᶠ p in l ×ˢ 𝓝 x,
      HasFDerivAt (f p.1) (D p.1 p.2) p.2 ∧ ‖D p.1 p.2‖ ≤ C) :
    Tendsto (fun p : ι × E => f p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp hd
  obtain ⟨r,hr,hrQ⟩ := Metric.eventually_nhds_iff.mp hQ
  have hnear : Tendsto (fun p : ι × E => ‖p.2 - x‖) (l ×ˢ 𝓝 x) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_snd
  have hdiff : Tendsto (fun p : ι × E => f p.1 p.2 - f p.1 x) (l ×ˢ 𝓝 x) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    have h0 : Tendsto (fun p : ι × E => C * ‖p.2 - x‖) (l ×ˢ 𝓝 x) (𝓝 0) := by
      simpa only [mul_zero] using hnear.const_mul C
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h0
    filter_upwards [tendsto_fst.eventually hP, tendsto_snd.eventually
      (Metric.ball_mem_nhds x hr)] with p hp hy
    change P p.1 at hp
    change p.2 ∈ Metric.ball x r at hy
    have H (z : E) (hz : z ∈ Metric.ball x r) :
        HasFDerivAt (f p.1) (D p.1 z) z ∧ ‖D p.1 z‖ ≤ C :=
      @hPQ p.1 hp z (@hrQ z hz)
    apply (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f p.1) (f' := D p.1) (C := C) (x := x) (y := p.2)
    · exact fun z hz => (H z hz).1.hasFDerivWithinAt
    · exact fun z hz => (H z hz).2
    · exact Metric.mem_ball_self hr
    · exact hy
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hdiff.add (h.comp tendsto_fst)

/-- The coefficient limit is joint in the filter index and the chart
coordinate. This follows from local uniform convergence to continuous
coefficients. No a priori derivative of the limiting field is used. -/
theorem equation [l.NeBot]
    (hfg : ∀ᶠ y in 𝓝 x, Tendsto (fun i => f i y) l (𝓝 (g y)))
    (hA : Tendsto (fun p : ι × E => A p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (B x)))
    (hb : ∃ C : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, ‖f p.1 p.2‖ ≤ C)
    (hd : ∀ᶠ p in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (A p.1 p.2 (f p.1 p.2)) p.2) :
    HasFDerivAt g (B x (g x)) x := by
  let D := fun i y => A i y (f i y)
  obtain ⟨C,hC⟩ := hb
  have hbound : ∀ᶠ p in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (D p.1 p.2) p.2 ∧
      ‖D p.1 p.2‖ ≤ (‖B x‖+1) * C := by
    filter_upwards [hd,hC,hA.norm.eventually (gt_mem_nhds (lt_add_one ‖B x‖))] with p h1 h2 h3
    exact ⟨h1,((A p.1 p.2).le_opNorm _).trans
      (mul_le_mul (le_of_lt h3) h2 (norm_nonneg _) (by positivity))⟩
  have hfj := joint (g := g) (D := D) hfg.self_of_nhds hbound
  have hev : Continuous (fun p : (W →L[ℝ] E →L[ℝ] W) × W => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlim : Tendsto (fun p : ι × E => D p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (B x (g x))) :=
    (hev.tendsto _).comp (hA.prodMk_nhds hfj)
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := f) (f' := D) (g' := fun _ => B x (g x)) _ hd hfg
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  exact (Metric.tendsto_nhds.mp hlim ε hε).mono fun p hp => by rw [dist_comm]; exact hp

/-- Bootstrap the first-order system on an open chart. -/
theorem smooth (hs : IsOpen s) (hb : ContDiffOn ℝ ∞ B s)
    (h : ∀ x ∈ s, HasFDerivAt g (B x (g x)) x) : ContDiffOn ℝ ∞ g s := by
  have hd : DifferentiableOn ℝ g s := fun x hx => (h x hx).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨hd,fun hn => ?_, ((contDiffOn_infty.mp hb n).clm_apply ih).congr
      (fun y hy => (h y hy).fderiv)⟩
    simp at hn

/-- A smooth limit solving the same linear first-order system on an
open set. All three analytic estimates are local in the base variable. -/
theorem smooth_limit [l.NeBot] (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B s)
    (hfg : ∀ x ∈ s, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hA : ∀ x ∈ s, Tendsto (fun p : ι × E => A p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (B x)))
    (hb : ∀ x ∈ s, ∃ C : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, ‖f p.1 p.2‖ ≤ C)
    (hd : ∀ x ∈ s, ∀ᶠ p in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (A p.1 p.2 (f p.1 p.2)) p.2) :
    ContDiffOn ℝ ∞ g s ∧ ∀ x ∈ s, HasFDerivAt g (B x (g x)) x := by
  have h (x : E) (hx : x ∈ s) : HasFDerivAt g (B x (g x)) x :=
    equation (f := f) (A := A) (g := g) (B := B)
      (eventually_of_mem (hs.mem_nhds hx) hfg) (hA x hx) (hb x hx) (hd x hx)
  exact ⟨smooth hs hB h,h⟩

end AncientKRF.LocalEquation
