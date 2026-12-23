import KRFPropagation.Window

/-! # Reduced length bounded away from zero at large scales -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 900000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

variable [ConnectedSpace M]

theorem reduced_gap_at_scale (h : F.KappaSolution J κ) (hb : b ≤ 0)
    {q p : M} (ht : 0 < T) (ht' : -b ≤ (Real.sqrt T/2)^2)
    (hc : Harnack.Height.radius F.S p b q ≤ Real.sqrt T/4)
    {δ : ℝ} (hl : ∀ u ≥ (Real.sqrt T/2)^2, ∀ z,
        (Harnack.Height.radius F.S z b q)^2 ≤ u → δ ≤ u * F.S.scalar (-u) z)
    (y : M) : min (1/64:ℝ) (δ/4) ≤ redLength F.S b p y T := by
  rw [redLength,le_div_iff₀ (by positivity)]
  by_contra! hfail
  obtain ⟨γ,hγ,hp,_,hh⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S b p y T ht _ hfail
  have hc' : Harnack.Height.radius F.S (γ 0) b q ≤ Real.sqrt T/4 := by rwa [hp]
  exact hh.not_ge (action_gap h hb hγ (Real.sqrt_pos.mpr ht) ht' hc' hl)

end AncientKRF.Reduced

universe u
namespace AncientKRF.Backward
open scoped Eternal
set_option maxHeartbeats 1050000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

/-- At one regular pole time the bounds hold for all sufficiently large
scales, uniformly in both the pole in the displayed region and the endpoint. -/
theorem reduced_gap (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ b < 0, ∃ q : M, ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ T : ℝ in atTop, ∀ p,
      Harnack.Height.radius F.S p b q ≤ Real.sqrt T/4 →
      redLength F.S b p p T ≤ C ∧ ∀ y, η ≤ redLength F.S b p y T := by
  obtain ⟨b,hb,q,δ,hδ,hbound⟩ := parabolic_lower h ha hx
  obtain ⟨U,hU⟩ := eventually_atTop.1 hbound
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay h.typeI_bound
  refine ⟨b,hb,q,min (1/64:ℝ) (δ/4),lt_min (by norm_num) (by positivity),
    K^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*U),
    eventually_ge_atTop (4*(-b))] with T ht ht₁ ht₂
  intro p hp
  have he : (Real.sqrt T/2)^2 = T/4 := by
    rw [div_pow,Real.sq_sqrt ht.le]
    norm_num
  have hu : U ≤ (Real.sqrt T/2)^2 := by linarith only [ht₁,he]
  have hv : -b ≤ (Real.sqrt T/2)^2 := by linarith only [ht₂,he]
  exact ⟨Reduced.pole_upper h k hb.le ht p,
    Reduced.reduced_gap_at_scale h hb.le ht hv hp (fun u hh => hU u (hu.trans hh))⟩

theorem reduced_gap_fixed (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ b < 0, ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ p : M, ∀ᶠ T : ℝ in atTop,
      redLength F.S b p p T ≤ C ∧ ∀ y, η ≤ redLength F.S b p y T := by
  obtain ⟨b,hb,q,η,hη,C,hC,hu⟩ := reduced_gap h ha hx
  refine ⟨b,hb,η,hη,C,hC,fun p => ?_⟩
  filter_upwards [hu,eventually_ge_atTop ((4 * Harnack.Height.radius F.S p b q)^2)]
    with T hT hq
  refine hT p ?_
  have hl := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_sq_eq_abs] at hl
  linarith only [(le_abs_self _).trans hl]

end AncientKRF.Backward
