import KRFSphere.Projection

/-! # Localizing a perturbation to a maximum set -/
noncomputable section
open Set Filter Metric
open scoped Topology

namespace AncientKRF.Sphere.Calculus

/-- A strict local maximum along the maximum set of b persists nearby
as an unconstrained local maximum after weighting the perturbation. -/
theorem local_perturb {b r : ℂ → ℝ} (hb : Continuous b) (hr : Continuous r)
    {p : ℂ} (hp : ∀ z, b z ≤ b p)
    (hl : ∀ᶠ z in 𝓝 p, z ≠ p → b z = b p → r z < r p)
    {S : Set ℂ} (hs : S ∈ 𝓝 p) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ z ∈ S, IsLocalMax (fun y => b y + ε * r y) z := by
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs hl)
  let F (a : ℝ) (z : ℂ) := b z + a * r z
  let P (a : ℝ) (z : ℂ) := r z < r p ∨ F a z < F a p
  have he : ∀ᶠ a in 𝓝 (0:ℝ), ∀ z ∈ sphere p δ, P a z := by
    apply (isCompact_sphere p δ).eventually_forall_of_forall_eventually
    intro z hz
    by_cases h : b z = b p
    · have hn : z ≠ p := ne_of_mem_sphere hz hδ.ne'
      have hk : r z < r p := (hsub (sphere_subset_closedBall hz)).2 hn h
      exact ((hr.comp continuous_snd).continuousAt.eventually (Iio_mem_nhds hk)).mono
        (fun _ h => Or.inl h)
    have hk : F 0 z < F 0 p := by simpa [F] using lt_of_le_of_ne (hp z) h
    have h₁ : Continuous (fun x : ℝ × ℂ => F x.1 x.2) := by unfold F; fun_prop
    have h₂ : Continuous (fun x : ℝ × ℂ => F x.1 p) := by unfold F; fun_prop
    exact (h₁.continuousAt.eventually_lt h₂.continuousAt hk).mono fun _ h => Or.inr h
  obtain ⟨ε,hε,hbdy⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from
    eventually_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds)).exists
  have hc : Continuous (F ε) := by unfold F; fun_prop
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall p δ).exists_isMaxOn
    ⟨p,mem_closedBall_self hδ.le⟩ hc.continuousOn
  have hi : z ∈ ball p δ := by
    apply lt_of_le_of_ne (mem_closedBall.mp hz)
    intro e
    have hn : F ε p ≤ F ε z := hm (mem_closedBall_self hδ.le)
    apply hn.not_gt
    rcases hbdy z e with h | h
    · exact add_lt_add_of_le_of_lt (hp z) (mul_lt_mul_of_pos_left h hε)
    exact h
  exact ⟨ε,hε,z,(hsub hz).1,hm.isLocalMax (closedBall_mem_nhds_of_mem hi)⟩

/-- Near a boundary point of the maximum set, minimize squared distance
in projected coordinates, keeping the center outside the maximum set. -/
theorem nearest_max {b : ℂ → ℝ} (hb : Continuous b)
    {p : ℂ} (hn : ¬ ∀ᶠ z in 𝓝 p, b z = b p)
    {T : Set ℂ} (ho : IsOpen T) (ht : p ∈ T)
    {W : ℂ → ℂ} (hw : ContinuousOn W T) (hi : InjOn W T) :
    ∃ q z : ℂ, z ∈ T ∧ W z ≠ W q ∧ b z = b p ∧
      ∀ᶠ y in 𝓝 z, b y = b z → ‖W z - W q‖^2 ≤ ‖W y - W q‖^2 := by
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ht)
  let F (q z : ℂ) := ‖W z - W q‖^2
  have he : ∀ᶠ q in 𝓝 p, ∀ z ∈ sphere p δ, F q p < F q z := by
    apply (isCompact_sphere p δ).eventually_forall_of_forall_eventually
    intro z hz
    have hzt := hsub (sphere_subset_closedBall hz)
    have h₁ : ContinuousAt (fun x : ℂ × ℂ => F x.1 p) (p,z) :=
      (continuousAt_const.sub ((hw.continuousAt (ho.mem_nhds ht)).comp continuousAt_fst)).norm.pow _
    have h₂ : ContinuousAt (fun x : ℂ × ℂ => F x.1 x.2) (p,z) :=
      (((hw.continuousAt (ho.mem_nhds hzt)).comp continuousAt_snd).sub
        ((hw.continuousAt (ho.mem_nhds ht)).comp continuousAt_fst)).norm.pow _
    apply h₁.eventually_lt h₂
    have hne : W z - W p ≠ 0 := sub_ne_zero.mpr
      (fun h => ne_of_mem_sphere hz hδ.ne' (hi hzt ht h))
    change F p p < F p z
    simp only [F,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact pow_pos (norm_pos_iff.mpr hne) _
  obtain ⟨q,⟨hq,hq'⟩,hneq⟩ := ((he.and (ho.eventually_mem ht)).and_frequently
    (not_eventually.mp hn)).exists
  let K := closedBall p δ ∩ {z | b z = b p}
  have hK : IsCompact K := (isCompact_closedBall p δ).inter_right (isClosed_eq hb continuous_const)
  have hpK : p ∈ K := ⟨mem_closedBall_self hδ.le,rfl⟩
  have hc : ContinuousOn (F q) K :=
    (((hw.mono (show K ⊆ T from fun _ h => hsub h.1)).sub continuousOn_const).norm.pow _)
  obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn ⟨p,hpK⟩ hc
  have hzt := hsub hz.1
  have hi' : z ∈ ball p δ := by
    apply lt_of_le_of_ne (mem_closedBall.mp hz.1)
    exact fun e => (hq z e).not_ge (hm hpK)
  refine ⟨q,z,hzt,fun h => hneq ((congrArg b (hi hzt hq' h).symm).trans hz.2),hz.2,?_⟩
  filter_upwards [closedBall_mem_nhds_of_mem hi'] with y hy h
  exact hm ⟨hy,h.trans hz.2⟩

end AncientKRF.Sphere.Calculus
end
