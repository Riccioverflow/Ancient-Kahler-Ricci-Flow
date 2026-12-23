import KRFPropagation.Selection
/-! # A uniform scalar lower bound at the prescribed marks -/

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

/-- A uniform ball estimate forces a bound at the center for an arbitrary
family of allowed marks. The contradiction uses the same fixed sequence
of marks at every stage of the convergence. -/
theorem lower_at_marks (h : F.KappaSolution J κ) (P : ℝ → M → Prop)
    {δ : ℝ} (ha : 0 < A) (hd : 0 < δ)
    (hv : ∀ᶠ T : ℝ in atTop, ∀ o, P T o →
        ∃ y, Harnack.Height.radius F.S o (-T) y < A*Real.sqrt T ∧ δ ≤ T*F.S.scalar (-T) y) :
    ∃ d > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ o, P T o → d ≤ T * F.S.scalar (-T) o := by
  refine uniform_of_no_decay P (fun T o => T * F.S.scalar (-T) o) ?_ ?_
  · intro T hT o _
    exact mul_nonneg hT.le (h.curvature (neg_nonpos.mpr hT.le) o).1
  intro T p hp ht hm hz
  let B := train h hp ht p
  have vis : Visible B A δ := by
    filter_upwards [ht.eventually hv] with i hi
    obtain ⟨y,hy,hy'⟩ := hi (p i) (hm i)
    change ∃ z ∈ riemannianBallOf ((F.dilate (hp i)).metric 0) (p i) A,
      δ ≤ (F.dilate (hp i)).scalar 0 z
    refine ⟨y,change_radius (hp i) (p i) y hy,?_⟩
    rw [F.dilate_scalar,zero_sub,mul_neg_one]
    exact hy'
  obtain ⟨d⟩ := seed_exists B
  exact cannot_decay d ha hd vis hz

/-- The detectability estimate applies on an expanding region in a single
later metric. The resulting lower bound is uniform on that region. -/
theorem parabolic_lower (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ b < 0, ∃ q : M, ∃ d > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ o, (Harnack.Height.radius F.S o b q)^2 ≤ T → d ≤ T * F.S.scalar (-T) o := by
  obtain ⟨b,hb,q,s,hs,δ,hd,hv⟩ := Propagation.visible h h.typeI_bound ha hx
  exact ⟨b,hb,q,lower_at_marks h (fun T o => (Harnack.Height.radius F.S o b q)^2 ≤ T) hs hd hv⟩

/-- A single positive lower bound works for every prescribed fixed point.
The threshold in backward time may depend on the point. -/
theorem fixed_lower (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ d > (0:ℝ), ∀ o : M, ∀ᶠ T : ℝ in atTop, d ≤ T * F.S.scalar (-T) o := by
  obtain ⟨b,_,q,d,hd,hv⟩ := parabolic_lower h ha hx
  refine ⟨d,hd,fun o => ?_⟩
  filter_upwards [hv,eventually_ge_atTop ((Harnack.Height.radius F.S o b q)^2)] with T ht hq
  exact ht o hq

/-- Both the lower and upper constants are independent of the fixed point. -/
theorem fixed_two_sided (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ o : M, ∀ᶠ T : ℝ in atTop,
      d ≤ T * F.S.scalar (-T) o ∧ T * F.S.scalar (-T) o ≤ C := by
  obtain ⟨d,hd,hl⟩ := fixed_lower h ha hx
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay h.typeI_bound
  refine ⟨d,hd,K^2,by positivity,fun o => ?_⟩
  filter_upwards [hl o,eventually_gt_atTop (0:ℝ)] with T ht hp
  refine ⟨ht,?_⟩
  have hn := neg_nonpos.mpr hp.le
  have hu := k (-T) hn o
  rw [Propagation.clock_sq hn,sub_neg_eq_add] at hu
  have he := (le_div_iff₀ (by positivity)).mp hu
  linarith only [he,(h.curvature hn o).1]

end Backward
end AncientKRF
