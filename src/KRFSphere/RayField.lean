import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Smoothness
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # One smooth parallel field on the entire half-line
Extend to negative times by a smooth cut-off. This gives a global smooth
variation for each length while keeping the field fixed on the ray. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace AncientKRF.Sphere.Ray
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {c : ℝ → M}
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

theorem parallel (g : SmoothRiemannianMetric I M) (hc : ContMDiff Iᵣ I ∞ c)
    (v : TangentSpace I (c 0)) :
    ∃ V : ∀ t, TangentSpace I (c t), V 0 = v ∧
      ContMDiff Iᵣ I.tangent ∞ (fun t => (⟨c t,V t⟩ : TangentBundle I M)) ∧
      (∀ t : ℝ, 0 ≤ t → covDerivAlong (I := I) g c V t = 0) ∧
      (∀ t : ℝ, 0 ≤ t → g.inner (c t) (V t) (V t) = g.inner (c 0) v v) := by
  have hc₂ : ContMDiff Iᵣ I (2 : ℕ∞) c := hc.of_le (by decide)
  let L := fun a : ℝ => 1 + |a|
  have hl (a : ℝ) : 0 < L a := by unfold L; positivity
  choose δ hd P hp hp' hpar hs using
    fun a : ℝ => parallelTransport_section_contMDiffOn_Ioo g c hc (hl a) v
  have hmem (a s : ℝ) (h : s ∈ Icc 0 (L a)) : s ∈ Ioo (-δ a) (L a + δ a) :=
    ⟨by linarith [h.1,hd a],by linarith [h.2,hd a]⟩
  have hagree (a b s : ℝ) (hs₀ : 0 ≤ s) (ha : s ≤ L a) (hb : s ≤ L b) :
      P a s = P b s := by
    apply parallel_transport_unique_of_eq_at_point g c (N := 2) le_rfl hc₂ (P a) (P b)
      (lo := 0) (hi := s) _ _ _ _ (t₀ := 0) ⟨le_rfl,hs₀⟩ ((hp a).trans (hp b).symm) s ⟨hs₀,le_rfl⟩
    · exact fun r hr => hp' a r (hmem a r ⟨hr.1,hr.2.trans ha⟩)
    · exact fun r hr => hp' b r (hmem b r ⟨hr.1,hr.2.trans hb⟩)
    · exact fun r hr => hpar a r (hmem a r ⟨hr.1,hr.2.trans ha⟩)
    · exact fun r hr => hpar b r (hmem b r ⟨hr.1,hr.2.trans hb⟩)
  let W := fun t : ℝ => P (max 1 t) t
  have hlen (t : ℝ) : t < L (max 1 t) := by
    unfold L
    linarith [(le_max_right 1 t).trans (le_abs_self _)]
  have he (t : ℝ) (ht : -δ 1 < t) :
      (∀ᶠ s in 𝓝 t, W s = P (max 1 t) s) ∧
      t ∈ Ioo (-δ (max 1 t)) (L (max 1 t) + δ (max 1 t)) := by
    by_cases hx : t < 1
    · rw [max_eq_left hx.le]
      refine ⟨?_,ht,?_⟩
      · filter_upwards [Iio_mem_nhds hx] with s hs'
        unfold W
        rw [max_eq_left (le_of_lt hs')]
      · unfold L; linarith [hd 1,abs_nonneg (1:ℝ)]
    refine ⟨?_,hmem _ _ ⟨by linarith,(hlen t).le⟩⟩
    filter_upwards [Ioi_mem_nhds (by linarith : 0 < t),Iio_mem_nhds (hlen t)] with s h₁ h₂
    exact hagree _ _ s (le_of_lt h₁) (hlen s).le (le_of_lt h₂)
  let χ (s : ℝ) := Real.smoothTransition (2 + 3 * s / δ 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun s => 2 + 3 * s / δ 1))
  let V := fun t : ℝ => χ t • W t
  have eq (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ s in 𝓝 t, V s = P (max 1 t) s := by
    filter_upwards [(he t (by linarith [hd 1])).1,
      Ioi_mem_nhds (show -δ 1 / 3 < t by linarith [hd 1])] with s hs' h'
    have h : 1 ≤ 2 + 3 * s / δ 1 := by
      have : -1 ≤ 3 * s / δ 1 := (le_div_iff₀ (hd 1)).mpr (by linarith [show -δ 1 / 3 < s from h'])
      linarith
    unfold V χ
    rw [Real.smoothTransition.one_of_one_le h,one_smul,hs']
  refine ⟨V,((eq 0 le_rfl).self_of_nhds).trans (hp _),?_,?_,?_⟩
  · intro t
    apply (contMDiffAt_tangentField_iff (V := V)).mpr
    refine ⟨hc t,?_⟩
    by_cases ht : -δ 1 < t
    · obtain ⟨hw,ht'⟩ := he t ht
      have hb := (contMDiffAt_tangentField_iff (V := P (max 1 t))).mp
        ((hs _).contMDiffAt (isOpen_Ioo.mem_nhds ht'))
      unfold V
      rw [chartRepAt_smulFun]
      apply hχ.contDiffAt.smul
      apply hb.2.congr_of_eventuallyEq
      filter_upwards [hw] with s h
      unfold chartRepAt
      rw [h]
    apply (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (show t < -2 * δ 1 / 3 by linarith [hd 1])] with s h
    have h' : 2 + 3 * s / δ 1 ≤ 0 := by
      have : 3 * s / δ 1 ≤ -2 := (div_le_iff₀ (hd 1)).mpr
        (by linarith [show s < -2 * δ 1 / 3 from h])
      linarith
    simp [chartRepAt,V,χ,Real.smoothTransition.zero_of_nonpos h']
  · intro t ht
    have h := covDerivAlong_congr_curve g V (P (max 1 t)) (EventuallyEq.refl _ c) (eq t ht)
    exact h.trans (hpar _ _ (he t (by linarith [hd 1])).2)
  intro t ht
  let a := max 1 t
  have h := parallel_transport_preserves_inner_product g c (N := 2) le_rfl hc₂
    (lo := 0) (hi := L a) (P a) (P a)
    (fun s h => hp' _ _ (hmem _ _ h)) (fun s h => hp' _ _ (hmem _ _ h))
    (fun s h => hpar _ _ (hmem _ _ h)) (fun s h => hpar _ _ (hmem _ _ h))
    t ⟨ht,(hlen t).le⟩
  rw [(eq t ht).self_of_nhds,← hp a]
  exact h

end AncientKRF.Sphere.Ray
end
