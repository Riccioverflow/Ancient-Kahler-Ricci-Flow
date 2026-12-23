import FullKRF.SmithIsolation
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.Prod

/-! # A fiber meeting nearby rays forces degeneracy on each two-plane -/
noncomputable section
namespace AncientKRF.Paper.Smith
open Set Function
variable {X : Type*}
set_option maxHeartbeats 750000


open Filter Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem plane_kernel {f : E → F} {v : E} {L : E →L[ℝ] F}
    (hd : HasFDerivAt f L v)
    (hr : ∀ U ∈ 𝓝 (1 : ℝ), ∀ᶠ x in 𝓝 v, ∃ b ∈ U, f (b • x) = f v)
    (w : E) (hk : ∀ a b : ℝ, L (a • v + b • w) = 0 → a = 0 ∧ b = 0) : False := by
  let A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hA (a b : ℝ) : A (a,b) = a • v + b • w := rfl
  have h0 : A (1,0) = v := by simp [hA]
  have hi : Injective (L.comp A) := by
    intro x y he
    have h : L (A (x-y)) = 0 := by rw [map_sub,map_sub]; exact sub_eq_zero.mpr he
    obtain ⟨h₁,h₂⟩ := hk (x.1-y.1) (x.2-y.2) h
    exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)
  have hd' : HasFDerivAt f L (A (1,0)) := by rwa [h0]
  have his := isolated_fiber (hd'.comp _ A.hasFDerivAt) hi
  have ht : Tendsto (fun p : ℝ × ℝ => (p.1,p.1*p.2)) (𝓝 (1,0)) (𝓝 (1,0)) := by
    simpa using ((continuous_fst.prodMk (continuous_fst.mul continuous_snd) :
      Continuous (fun p : ℝ × ℝ => (p.1,p.1*p.2))).tendsto (1,0))
  obtain ⟨U,hu,V,hv,hs⟩ := mem_nhds_prod_iff.mp (ht.eventually his)
  have hc : Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) := by
    simpa using! ((continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun t : ℝ => v + t • w)).tendsto 0)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,htV,b,hU,hb⟩ := (he.and (((eventually_mem_set.mpr hv).and
    (hc.eventually (hr U hu))).filter_mono nhdsWithin_le_nhds)).exists
  have hh : (b,b*t) = ((1:ℝ),(0:ℝ)) := by
    apply hs (show (b,t) ∈ U ×ˢ V from ⟨hU,htV⟩)
    change f (A (b,b*t)) = f (A (1,0))
    rwa [h0,hA,← smul_smul,← smul_add]
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
  rw [h₁,one_mul] at h₂
  exact ht₀.ne' h₂


end AncientKRF.Paper.Smith
end
