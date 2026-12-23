import FullKRF.SimonsQProduct
import FullKRF.PicTime
import FullKRF.ConeNormal

/-! # A minimum principle for a compact family of moving linear tests -/
noncomputable section
namespace AncientKRF.Paper.Simons
open Rigidity CurvatureTrace
open scoped RealInnerProductSpace
set_option maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency true

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "EndV" => Module.End ℝ V
local notation "𝓡" => Rigidity.Operator V
variable {H : Submodule ℝ (Module.End ℝ V)}
    {R T : Rigidity.Operator V} {A B : Module.End ℝ V} {x y z w : V}
    {U : Submodule ℝ (Rigidity.Operator V)} {E : Submodule ℝ V}

namespace Reaction
variable {ι : Type*} [Fintype ι] {e : OrthonormalBasis ι ℝ V}
    {S : Rigidity.Operator V} {c : ℝ}
open DifferentialGeometry.Geometry.Curvature Isotropic Isotropic.Pinching
local notation "Pairs" => Vec ι × Vec ι

open Set Filter Topology
open DifferentialGeometry.Analysis.Parabolic

private theorem on_left {f : ℝ → ℝ} {r t : ℝ} (hd : HasDerivAt f r t)
    (ht : 0 < t) (hm : ∀ s ∈ Ico 0 t, f t ≤ f s) : r ≤ 0 := by
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm s ⟨hs.1.le,hs.2⟩))
    (sub_nonpos.mpr hs.2.le)

private theorem exp_test {f : ℝ → ℝ} {r t L : ℝ} (hd : HasDerivAt f r t)
    (ht : 0 < t) (hn : f t < 0) (he : L * f t ≤ r)
    (hm : ∀ s ∈ Ico 0 t, Real.exp (-(L+1)*t)*f t ≤ Real.exp (-(L+1)*s)*f s) : False := by
  let c := -(L+1)
  have h' : HasDerivAt (fun s => Real.exp (c*s)) (Real.exp (c*t)*c) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul c).exp
  have hx := on_left (h'.mul hd) ht hm
  have hpos : 0 < Real.exp (c*t)*(c*f t+r) :=
    mul_pos (Real.exp_pos _) (by unfold c; linarith only [he,hn])
  exact hpos.not_ge (by rw [mul_add,← mul_assoc]; exact hx)

theorem moving_minimum {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {b L : ℝ} {f g : ℝ → X → ℝ}
    (hc : ContinuousOn (fun p : ℝ × X => f p.1 p.2) (Icc 0 b ×ˢ K))
    (hi : ∀ x ∈ K, 0 ≤ f 0 x)
    (hd : ∀ s ∈ Ioc 0 b, ∀ x ∈ K, HasDerivAt (fun t => f t x) (g s x) s)
    (hr : ∀ s ∈ Ioc 0 b, ∀ x ∈ K, f s x < 0 → (∀ y ∈ K, f s x ≤ f s y) → L*f s x ≤ g s x) :
    ∀ s ∈ Icc 0 b, ∀ x ∈ K, 0 ≤ f s x := by
  intro s hs x hx
  by_contra! hn
  let c := -(L+1)
  let F (p : ℝ × X) := Real.exp (c*p.1) * f p.1 p.2
  have hF : ContinuousOn F (Icc 0 b ×ˢ K) :=
    (show Continuous (fun p : ℝ × X => Real.exp (c*p.1)) by fun_prop).continuousOn.mul hc
  have hK : IsCompact (Icc (0:ℝ) b ×ˢ K) := isCompact_Icc.prod hk
  have hne : (Icc (0:ℝ) b ×ˢ K).Nonempty := ⟨(s,x),hs,hx⟩
  have hmin : ∃ p ∈ Icc (0:ℝ) b ×ˢ K, ∀ q ∈ Icc (0:ℝ) b ×ˢ K, F p ≤ F q := by
    obtain ⟨p,hp,h⟩ := hK.exists_isMinOn hne hF
    exact ⟨p,hp,fun _ hq => h hq⟩
  obtain ⟨⟨t,y⟩,hty,hm⟩ := hmin
  have ht : t ∈ Icc 0 b := hty.1
  have hy : y ∈ K := hty.2
  have hm' (r : ℝ) (z : X) (h : r ∈ Icc 0 b) (hz : z ∈ K) :
      Real.exp (c*t)*f t y ≤ Real.exp (c*r)*f r z := hm (r,z) ⟨h,hz⟩
  have hl := (hm' s x hs hx).trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hn)
  have hp : f t y < 0 := by
    by_contra! hg
    exact hl.not_ge (mul_nonneg (Real.exp_pos _).le hg)
  have ht' : t ∈ Ioc 0 b := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,ht.2⟩
    rintro rfl
    exact hp.not_ge (hi y hy)
  have hq := hr t ht' y hy hp (fun z hz => (mul_le_mul_iff_right₀ (Real.exp_pos (c*t))).mp
    (hm' t z ht hz))
  exact exp_test (f := fun s => f s y) (L := L) (hd t ht' y hy) ht'.1 hp hq
    (fun r h => hm' r y ⟨h.1,h.2.le.trans ht.2⟩ hy)

end Reaction

end AncientKRF.Paper.Simons
end
