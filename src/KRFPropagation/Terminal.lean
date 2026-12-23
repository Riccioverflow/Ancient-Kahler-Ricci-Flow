import KRFPropagation.Territory

/-! # Uniform bounds for terminal and earlier poles -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 1450000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ} (c : Seed B)

variable [ConnectedSpace M]
open DifferentialGeometry.RicciFlow.Perelman
open Filter Set

/-- A common reference point in the terminal metric works for every
fixed parabolic radius. The lower constant may depend on that radius. -/
theorem terminal_lower (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ q : M, ∀ R : ℝ, 0 ≤ R → ∃ δ > (0:ℝ), ∀ᶠ u : ℝ in atTop, ∀ z,
      Harnack.Height.radius F.S z 0 q ≤ R*Real.sqrt u → δ ≤ u*F.S.scalar (-u) z := by
  obtain ⟨q,hq⟩ := Reduced.terminal_visible h h.typeI_bound ha hx
  refine ⟨q,fun R hR => ?_⟩
  obtain ⟨A,hA,d,hd,hv⟩ := hq R hR
  exact lower_at_marks h (fun u z => Harnack.Height.radius F.S z 0 q ≤ R*Real.sqrt u)
    hA hd hv

/-- There are constants independent of the pole time b, the pole location p
in a growing ball, and the arbitrary endpoint y. Here b ranges from −T/4 to 0.
The metric in the distance lower bound is the actual pole metric. -/
theorem terminal_gap (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ q : M, ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ T : ℝ in atTop,
    ∀ b ∈ Icc (-(T/4)) 0, ∀ p : M, Harnack.Height.radius F.S p b q ≤ Real.sqrt T/4 →
      redLength F.S b p p T ≤ C ∧ ∀ y,
        max η ((Harnack.Height.radius F.S p b y)^2 / (4*T)) ≤ redLength F.S b p y T := by
  obtain ⟨q,hq⟩ := terminal_lower h ha hx
  obtain ⟨δ,hδ,hl⟩ := hq 1 zero_le_one
  obtain ⟨U,hU⟩ := eventually_atTop.1 hl
  obtain ⟨K,hK,k⟩ := Propagation.cap_of_decay h.typeI_bound
  refine ⟨q,min (1/64:ℝ) (δ/4),lt_min (by norm_num) (by positivity),
    K^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (4*U)] with T ht hu
  intro b hb p hp
  have he : (Real.sqrt T/2)^2 = T/4 := by
    rw [div_pow,Real.sq_sqrt ht.le]
    norm_num
  have ht' : -b ≤ (Real.sqrt T/2)^2 := by linarith only [he,hb.1]
  have hbound : ∀ u ≥ (Real.sqrt T/2)^2, ∀ z,
      (Harnack.Height.radius F.S z b q)^2 ≤ u → δ ≤ u * F.S.scalar (-u) z := by
    intro u hur z hz
    apply hU u (by linarith only [hur,hu,he]) z
    rw [one_mul]
    have hm := Propagation.distance_mono h z q hb.2 (le_refl (0:ℝ))
    have hd := Real.sqrt_le_sqrt hz
    rw [Real.sqrt_sq_eq_abs] at hd
    exact hm.trans ((le_abs_self _).trans hd)
  exact ⟨Reduced.pole_upper h k hb.2 ht p, fun y =>
    max_le (Reduced.reduced_gap_at_scale h hb.2 ht ht' hp hbound y)
      (Reduced.distance_lower h hb.2 ht p y)⟩

/-- Fixed-pole specialization, including the endpoint time of the ancient flow. -/
theorem terminal_gap_fixed (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ b ≤ (0:ℝ), ∀ p : M, ∀ᶠ T : ℝ in atTop,
      redLength F.S b p p T ≤ C ∧ ∀ y,
        max η ((Harnack.Height.radius F.S p b y)^2 / (4*T)) ≤ redLength F.S b p y T := by
  obtain ⟨q,η,hη,C,hC,hg⟩ := terminal_gap h ha hx
  refine ⟨η,hη,C,hC,fun b hb p => ?_⟩
  filter_upwards [hg,eventually_ge_atTop (-4*b),
    eventually_ge_atTop ((4 * Harnack.Height.radius F.S p b q)^2)] with T hT ht hd
  have he := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq_eq_abs] at he
  exact hT b ⟨by linarith only [ht],hb⟩ p (by linarith only [(le_abs_self _).trans he])

end Backward
end AncientKRF
