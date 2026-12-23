import KRFPropagation.Uniform
import DifferentialGeometry.Geometry.Metric.Distance.Basic

/-! # A bound uniform over whole rescaled balls -/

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

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] in
/-- Move the center of a high-point estimate by at most R in the rescaled
metric. The amplitude remains exactly the same. -/
theorem change_center {T R : ℝ} {p z y : M}
    (hz : Harnack.Height.radius F.S p (-T) z ≤ R*Real.sqrt T)
    (hy : Harnack.Height.radius F.S p (-T) y < A*Real.sqrt T) :
    Harnack.Height.radius F.S z (-T) y < (R+A)*Real.sqrt T := by
  unfold Harnack.Height.radius at hz hy ⊢
  rw [riemannianEDistOf_comm _ p z] at hz
  rw [add_mul]
  exact (riemannianEDistOf_toReal_triangle (F.S.metric (-T)) z p y
    (riemannianEDistOf_ne_top _ _ _) (riemannianEDistOf_ne_top _ _ _)).trans_lt
    (add_lt_add_of_le_of_lt hz hy)

/-- The thresholds are uniform for all centers in an expanding ball of a
single later metric, and the controlled ball at time −T has arbitrary
fixed radius R after rescaling. -/
theorem parabolic_ball_lower (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ b < 0, ∃ q : M, ∀ R : ℝ, 0 ≤ R → ∃ d > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      ∀ p, (Harnack.Height.radius F.S p b q)^2 ≤ T →
        ∀ z, Harnack.Height.radius F.S p (-T) z ≤ R*Real.sqrt T →
          d ≤ T*F.S.scalar (-T) z := by
  obtain ⟨b,hb,q,s,hs,δ,hd,hv⟩ := Propagation.visible h h.typeI_bound ha hx
  refine ⟨b,hb,q,fun R hR => ?_⟩
  let P : ℝ → M → Prop := fun T z =>
    ∃ p, (Harnack.Height.radius F.S p b q)^2 ≤ T ∧
      Harnack.Height.radius F.S p (-T) z ≤ R*Real.sqrt T
  have hv' : ∀ᶠ T : ℝ in atTop, ∀ z, P T z →
      ∃ y, Harnack.Height.radius F.S z (-T) y < (R+s)*Real.sqrt T ∧
        δ ≤ T*F.S.scalar (-T) y := by
    filter_upwards [hv] with T hT
    rintro z ⟨p,hp,hz⟩
    obtain ⟨y,hy,hu⟩ := hT p hp
    exact ⟨y,change_center hz hy,hu⟩
  obtain ⟨d,hd',hr⟩ := lower_at_marks h P (add_pos_of_nonneg_of_pos hR hs) hd hv'
  refine ⟨d,hd',?_⟩
  filter_upwards [hr] with T hT
  exact fun p hp z hz => hT z ⟨p,hp,hz⟩

/-- The two constants are independent of the fixed center. Only the
lower constant depends on the radius. -/
theorem two_sided_on_balls (h : F.KappaSolution J κ)
    {a : ℝ} (ha : a ≤ 0) {x : M} (hx : metricRm04At (F.S.metric a) x ≠ 0) :
    ∃ C > (0:ℝ), ∀ R : ℝ, 0 ≤ R → ∃ d > (0:ℝ), ∀ p : M, ∀ᶠ T : ℝ in atTop,
      ∀ z, Harnack.Height.radius F.S p (-T) z ≤ R*Real.sqrt T →
        d ≤ T*F.S.scalar (-T) z ∧ T*F.S.scalar (-T) z ≤ C := by
  obtain ⟨K,hk,k⟩ := Propagation.cap_of_decay h.typeI_bound
  obtain ⟨b,_,q,hh⟩ := parabolic_ball_lower h ha hx
  refine ⟨K^2,by positivity,fun R hR => ?_⟩
  obtain ⟨d,hd,hu⟩ := hh R hR
  refine ⟨d,hd,fun p => ?_⟩
  filter_upwards [hu,eventually_ge_atTop ((Harnack.Height.radius F.S p b q)^2),
    eventually_gt_atTop (0:ℝ)] with T hT he hp
  intro z hz
  refine ⟨hT p he z hz,?_⟩
  have hn := neg_nonpos.mpr hp.le
  have hb := k (-T) hn z
  rw [Propagation.clock_sq hn,sub_neg_eq_add] at hb
  have hj := (le_div_iff₀ (by positivity)).mp hb
  linarith only [hj,(h.curvature hn z).1]

end Backward
end AncientKRF
