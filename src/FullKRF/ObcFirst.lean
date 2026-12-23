import FullKRF.ObcCompact

/-! # Unit contact at the first time and nonnegativity up to that time -/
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

variable [BoundarylessManifold I M]

/-- Strict failure can be detected at a slightly earlier time and in
the same tangent space. Renormalization uses the metric at that time. -/
theorem previous_bad (hk : F.Kahler J) (h : WindowData F.S a b o W U)
    (hd : Continuous d) (hb : b < 0) (ht : t ∈ Icc a b) (hw : 0 < W t x)
    (hn : test (gₜ) J (4 / W t x) (d t) u v < 0) :
    ∃ s ∈ Icc a b, Bad F J W d U s ∧ s < t := by
  obtain ⟨ha,hx⟩ := h.inside t ht x hw
  have ht' := ht.2.trans_lt hb
  have h₁ := gauge_lt hw hn
  have h₂ : ContinuousAt (fun s => W s x) t :=
    (h.cont t ht' x).comp (f := fun s => (s,x)) (continuous_id.prodMk continuous_const).continuousAt
  have h₃ : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have h₄ : ∀ᶠ s in 𝓝[<] t, a < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha)
  have h₅ := (gauge_time hk h hd ht' u v).continuousWithinAt (s := Iio t)
  obtain ⟨s,hs,hs',hp,hg⟩ := (h₃.and (h₄.and
    ((h₂.continuousWithinAt.tendsto.eventually (lt_mem_nhds hw)).and
      (h₅.tendsto.eventually (gt_mem_nhds h₁))))).exists
  change 0 < W s x at hp
  have hs₀ := hs.trans ht'
  have hn' : test (F.S.metric s) J (4 / W s x) (d s) u v < 0 := by
    have hneg := (max_lt_iff.mp hg).2
    unfold test
    field_simp
    linarith only [hneg]
  obtain ⟨z,w,hz,hw',hn''⟩ := negative_unit (hk s hs₀.le) hn'
  exact ⟨s,⟨hs'.le,hs.le.trans ht.2⟩,⟨x,hx,z,w,hz,hw',(gauge_lt hp hn'').le⟩,hs⟩

theorem first_zero (hk : F.Kahler J) (h : WindowData F.S a b o W U)
    (hd : Continuous d) (hp : ∀ t ∈ Icc a b, 0 < d t)
    (ho : ∀ t < 0, ∀ x, WeakOrth (F.S.metric t) J x)
    (hb : b < 0) (fail : ∃ s ∈ Icc a b, Bad F J W d U s) :
    ∃ t ∈ Icc a b, ∃ x, ∃ u v : TangentSpace I x, 0 < W t x ∧
      (F.S.metric t).inner x u u = 1 ∧ (F.S.metric t).inner x v v = 1 ∧
      test (F.S.metric t) J (4 / W t x) (d t) u v = 0 ∧
      ∀ s ∈ Icc a t, ∀ y, 0 < W s y → ∀ z w : TangentSpace I y,
        0 ≤ test (F.S.metric s) J (4 / W s y) (d s) z w := by
  obtain ⟨t,⟨ht,x,_,u,v,hu,hv,hg⟩,hmin⟩ :=
    (bad_compact hk h hd hb).exists_isMinOn fail continuous_id.continuousOn
  have hw : 0 < W t x := by
    refine (h.nn t ht x).lt_of_ne ?_
    intro he
    rw [← he] at hg
    exact (gauge_boundary (ho t (ht.2.trans_lt hb) x) (hp t ht) hu hv).not_ge hg
  have hs : ∀ s ∈ Icc a t, ∀ y, 0 < W s y → ∀ z w : TangentSpace I y,
      0 ≤ test (F.S.metric s) J (4 / W s y) (d s) z w := by
    intro s hs y hy z w
    by_contra! hn
    obtain ⟨r,hr,hb',hr'⟩ := previous_bad hk h hd hb ⟨hs.1,hs.2.trans ht.2⟩ hy hn
    exact (hr'.trans_le hs.2).not_ge (hmin (show r ∈ {q | q ∈ Icc a b ∧ Bad F J W d U q}
      from ⟨hr,hb'⟩))
  exact ⟨t,ht,x,u,v,hw,hu,hv,(gauge_le hw hg).antisymm
    (hs t ⟨ht.1,le_rfl⟩ x hw u v),hs⟩

end AncientKRF.Paper.Orthogonal
end
