import FullKRF.StripPair

/-! # Euclidean dimension from small distortion at finitely many test points -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


namespace FlatTest
abbrev V (m : ℕ) := EuclideanSpace ℝ (Fin m)
variable {m l : ℕ} {δ : ℝ}

def Fits (m l : ℕ) (δ : ℝ) : Prop :=
  ∃ f : V m → V l, f 0 = 0 ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    dist (f x) (f y) ≤ (1+δ)*dist x y ∧
    dist x y ≤ (1+δ)*(dist (f x) (f y)+δ)

theorem limit_bounds {d e : ℝ} {u w : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 e))
    (h : ∀ i, w i ≤ (1+u i)*d ∧ d ≤ (1+u i)*(w i+u i)) : e = d := by
  have h₁ : Tendsto (fun i => (1+u i)*d) atTop (𝓝 d) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.add hu).mul_const d
  have h₂ : Tendsto (fun i => (1+u i)*(w i+u i)) atTop (𝓝 e) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)) |>.add hu).mul (hw.add hu)
  exact le_antisymm
    (le_of_tendsto_of_tendsto hw h₁ (Eventually.of_forall fun i => (h i).1))
    (ge_of_tendsto h₂ (Eventually.of_forall fun i => (h i).2))

/-- A limit of the images of a Euclidean frame is an orthonormal family.
This argument also covers either space being zero-dimensional. -/
theorem le_of_fits (h : ∀ δ : ℝ, 0 < δ → Fits m l δ) : m ≤ l := by
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
  choose f hzero hbound using fun i => h (u i) (hu i).1
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let v : ℕ → Fin m → V l := fun i j => f i (e j)
  have hb (i : ℕ) : v i ∈ Metric.closedBall (0 : Fin m → V l) 2 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
    intro j
    have h₁ := (hbound i (e j) 0 (e.norm_eq_one j).le (by simp)).1
    rw [hzero,dist_zero_right,dist_zero_right,e.norm_eq_one] at h₁
    change ‖f i (e j)‖ ≤ 2
    linarith [(hu i).2]
  obtain ⟨w,_,φ,hφ,hw⟩ :=
    (isCompact_closedBall (0 : Fin m → V l) 2).tendsto_subseq hb
  have hlim (j : Fin m) : Tendsto (fun i => f (φ i) (e j)) atTop (𝓝 (w j)) :=
    tendsto_pi_nhds.mp hw j
  have hn (j : Fin m) : ‖w j‖ = ‖e j‖ := by
    apply limit_bounds (ht.comp hφ.tendsto_atTop) (hlim j).norm
    intro i
    have hi := hbound (φ i) (e j) 0 (e.norm_eq_one j).le (by simp)
    simpa only [hzero,dist_zero_right,Function.comp_apply] using hi
  have hd (i j : Fin m) : dist (w i) (w j) = dist (e i) (e j) :=
    limit_bounds (ht.comp hφ.tendsto_atTop) ((hlim i).dist (hlim j))
      fun r => hbound (φ r) _ _ (e.norm_eq_one i).le (e.norm_eq_one j).le
  have ho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← orthonormal_iff_ite.mp e.orthonormal i j]
    have he := hd i j
    rw [dist_eq_norm,dist_eq_norm] at he
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,hn,hn,he]
  simpa only [Fintype.card_fin,V,finrank_euclideanSpace_fin] using
    ho.linearIndependent.fintype_card_le_finrank

theorem eventually_le (m l : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), Fits m l δ → m ≤ l := by
  by_cases h : m ≤ l
  · exact Eventually.of_forall fun _ _ => h
  have hn : ¬ ∀ t : ℝ, 0 < t → Fits m l t := fun he => h (le_of_fits he)
  push Not at hn
  obtain ⟨t,ht,hno⟩ := hn
  filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with δ hδ hlt
  rintro ⟨f,hf,hu⟩
  apply (hno _).elim
  have hp : 0 < δ := hδ
  have hd : δ ≤ t := le_of_lt hlt
  refine ⟨f,hf,fun x y hx hy => ?_⟩
  obtain ⟨h₁,h₂⟩ := hu x y hx hy
  exact ⟨h₁.trans (by gcongr),h₂.trans (by gcongr)⟩

theorem threshold (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m l : ℕ, m ≤ n → l ≤ n → Fits m l δ → m ≤ l := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ),
      ∀ m l : Fin (n+1), Fits m.val l.val δ → m.val ≤ l.val :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_le _ _
  obtain ⟨δ,hδ,hfit⟩ := (eventually_mem_nhdsWithin.and h).exists
  exact ⟨δ,hδ,fun m l hm hl => hfit ⟨m,by omega⟩ ⟨l,by omega⟩⟩

end FlatTest

end Paper
end AncientKRF
end
