import FullKRF.ObcFirst
import FullKRF.ObcContact

/-! # Positivity of the perturbed test up to the end of the chosen time interval -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


open Filter Set Harnack.Local
open scoped Topology
variable [I.Boundaryless] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M]
  {F : AncientFlow I M} {o : M} {a b t : ℝ} {W : ℝ → M → ℝ} {U : Set M} {d : ℝ → ℝ}
local notation "gₜ" => F.S.metric t

variable [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] {L : ℝ}
local notation "Rk" => Module.finrank ℝ E

theorem contact_impossible (hk : F.Kahler J) (h : WindowData F.S a b o W U)
    (ho : ∀ t < 0, ∀ x, WeakOrth (F.S.metric t) J x)
    (hb : b < 0) (hL : 0 ≤ L)
    (hbnd : ∀ t ∈ Icc a b, ∀ y ∈ U, rmNorm (F.S.metric t) y ≤ L)
    (hd : Continuous d) (hp : ∀ t ∈ Icc a b, 0 < d t)
    (hq : ∀ t ∈ Icc a b, d t ≤ 1)
    (he : ∀ t, HasDerivAt d (cost Rk L * d t) t)
    (fail : ∃ s ∈ Icc a b, Bad F J W d U s) : False := by
  obtain ⟨t,ht,y,z,w,hw,hz,hw',hm,hs⟩ := first_zero hk h hd hp ho hb fail
  obtain ⟨ha,hy⟩ := h.inside t ht y hw
  obtain ⟨f,hf⟩ := h.upper t ht y hw
  have ht' := ht.2.trans_lt hb
  rw [← hf.eq] at hm
  have h₀ : 0 ≤ f t y := by rw [hf.eq]; positivity
  refine no_contact (F := F) (hk t ht'.le) ht' hz hw' hL (hbnd t ht y hy)
    hf.jet h₀ hf.lower (he t) (hp t ht) (hq t ht) hm ?_ ?_
  · filter_upwards [hf.space] with p h₁
    intro u v
    exact (hs t ⟨ht.1,le_rfl⟩ p h₁.1 u v).trans (test_mono _ _ h₁.2 _ _ _)
  · have ha' : ∀ᶠ s in 𝓝[<] t, a < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
    have ht'' : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    filter_upwards [hf.past,ha',ht''] with s h₁ h₂ h₃
    exact (hs s ⟨h₂.le,h₃.le⟩ y h₁.1 z w).trans (test_mono _ _ h₁.2 _ _ _)

theorem center_estimate (hk : F.Kahler J) (h : WindowData F.S a b x W U)
    (ho : ∀ t < 0, ∀ x, WeakOrth (F.S.metric t) J x)
    (ha : a < b) (hb : b < 0) (hδ : 0 < δ) (hδ' : δ ≤ 1) (u v : Vx) :
    0 ≤ test (F.S.metric b) J (4 / (b-a)) δ u v := by
  obtain ⟨L,hL,hbnd⟩ := bound_region F h.compact a hb
  let C := cost Rk L
  have hc : 0 < C := cost_pos _ hL
  let d := fun t => δ * Real.exp (C*(t-b))
  have he (t) : HasDerivAt d (cost Rk L * d t) t := by
    have h₁ := ((((hasDerivAt_id' t).sub_const b).const_mul C).exp).const_mul δ
    refine h₁.congr_deriv ?_
    unfold d C
    ring
  have hp (t) (_ : t ∈ Icc a b) : 0 < d t := by unfold d; positivity
  have hq (t) (ht : t ∈ Icc a b) : d t ≤ 1 :=
    (mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr ht.2)))).trans hδ'
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  by_contra! hn
  have h₀ : d b = δ := by simp [d]
  rw [← h.center,← h₀] at hn
  obtain ⟨s,hs,hs',_⟩ := previous_bad hk h hd hb ⟨ha.le,le_rfl⟩
    (by rw [h.center]; exact sub_pos.mpr ha) hn
  exact contact_impossible hk h ho hb hL hbnd hd hp hq he ⟨s,hs,hs'⟩

end AncientKRF.Paper.Orthogonal
end
