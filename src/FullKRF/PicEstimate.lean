import FullKRF.PicFirst

/-! # Localized isotropic lower estimate on an arbitrary finite time interval -/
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
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open Harnack.Local
open Orthogonal (WindowData)
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
variable {a : ℝ} {o : M} {W : ℝ → M → ℝ} {U : Set M} {k : ℝ → ℝ}

variable [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]

theorem contact_impossible (ho : WeakPIC1 F) (h : WindowData F.S a b o W U)
    (hb : b < 0) (hbnd : ∀ t ∈ Icc a b, ∀ y ∈ U, rmNorm (F.S.metric t) y ≤ L)
    (hk : Continuous k) (hp : ∀ t ∈ Icc a b, 0 < k t)
    (hq : ∀ t ∈ Icc a b, k t ≤ 1)
    (he : ∀ t, HasDerivAt k (cost n (4*L) * k t) t)
    (fail : ∃ s ∈ Icc a b, Bad F W k U s) : False := by
  obtain ⟨t,ht,y,z,w,hw,hz,hw',hz',hm,hs⟩ := first_zero h hk hp ho hb fail
  obtain ⟨ha,hy⟩ := h.inside t ht y hw
  obtain ⟨f,hf⟩ := h.upper t ht y hw
  have ht' := ht.2.trans_lt hb
  rw [← hf.eq] at hm
  have h₀ : 0 ≤ f t y := by rw [hf.eq]; positivity
  refine no_contact ho ht' hz hw' hz' (hbnd t ht y hy)
    hf.jet h₀ hf.lower (he t) (hp t ht) (hq t ht) hm ?_ ?_
  · filter_upwards [hf.space] with p h₁
    exact Good.mono (hs t ⟨ht.1,le_rfl⟩ p h₁.1) h₁.2
  · have ha' : ∀ᶠ s in 𝓝[<] t, a < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
    have ht'' : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    filter_upwards [hf.past,ha',ht''] with s h₁ h₂ h₃
    exact Good.mono (hs s ⟨h₂.le,h₃.le⟩ y h₁.1) h₁.2

theorem center_estimate (ho : WeakPIC1 F) (h : WindowData F.S a b x W U)
    (ha : a < b) (hb : b < 0) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    Good (F.S.metric b) x (4 / (b-a)) δ := by
  obtain ⟨L,hL,hbnd⟩ := Orthogonal.bound_region F h.compact a hb
  let C := cost n (4*L)
  have hc : 0 < C := cost_pos _ (by positivity)
  let k := fun t => δ * Real.exp (C*(t-b))
  have he (t) : HasDerivAt k (cost n (4*L) * k t) t := by
    have h₁ := ((((hasDerivAt_id' t).sub_const b).const_mul C).exp).const_mul δ
    refine h₁.congr_deriv ?_
    unfold k C
    ring
  have hp (t) (_ : t ∈ Icc a b) : 0 < k t := by unfold k; positivity
  have hq (t) (ht : t ∈ Icc a b) : k t ≤ 1 :=
    (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr ht.2)))).trans hδ'
  have hk : Continuous k := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  intro u v hz
  by_contra! hn
  have h₀ : k b = δ := by simp [k]
  rw [← h.center,← h₀] at hn
  obtain ⟨s,hs,hs',_⟩ := previous_bad h hk hb ⟨ha.le,le_rfl⟩
    (by rw [h.center]; exact sub_pos.mpr ha) hz hn
  exact contact_impossible ho h hb hbnd hk hp hq he ⟨s,hs,hs'⟩

end Isotropic

end Paper
end AncientKRF
end
