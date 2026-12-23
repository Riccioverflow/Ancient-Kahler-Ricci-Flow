import KRFPropagation.Balls
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation
import DifferentialGeometry.Geometry.Metric.Comparison.CurveEnergy

/-! # The regularized action under the original bisectional curvature assumption -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 235000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}


omit [BoundarylessManifold I M] in
theorem integrable (F : AncientFlow I M) (hb : b ≤ 0) (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ)
    (a d : ℝ) : IntervalIntegrable (lRegularizedLagrangian F.S b γ) volume a d := by
  have hc : ContinuousOn (lRegularizedLagrangian F.S b γ) (uIcc a d) := by
    have hm : Continuous (fun r : ℝ => (b,r)) :=
      continuous_const.prodMk continuous_id
    have he := lRegularizedLagrangian_continuousOn_carrier F.S F.onPast γ hγ
    have hmaps : MapsTo (fun r : ℝ => (b,r)) (uIcc a d)
        {q : ℝ × ℝ | q.1 - q.2^2 ∈ Iic (0:ℝ)} := by
      intro r _
      exact (sub_le_self b (sq_nonneg r)).trans hb
    have hg := he.comp (f := fun r : ℝ => (b,r)) hm.continuousOn hmaps
    simpa only [Function.comp_def] using hg
  exact hc.intervalIntegrable

theorem coefficient (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (r : ℝ) (y : M) (v : TangentSpace I y) :
    (F.S.metric b).inner y v v ≤ (F.S.metric (b-r^2)).inner y v v := by
  have hs := sub_le_self b (sq_nonneg r)
  have ha : ∀ t ∈ Ioo (b-r^2) b, ∀ z : M, ∀ w : TangentSpace I z,
      0 ≤ F.S.ricciAt t z (vec2 w w) := by
    intro t ht z w
    have ht' := ht.2.le.trans hb
    exact ricci_nonneg (h.kahler t ht') z (h.bk t ht' z) w
  exact Estimates.metric_inner_antitoneOn_of_ricci_nonnegative_interior
    F.S F.onPast (fun _ ht => ht.2.trans hb)
    (fun _ ht => ht.2.trans_le hb) ha y v ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem potential_le (b : ℝ) (γ : ℝ → M) (r : ℝ) :
    2*r^2 * F.S.scalar (b-r^2) (γ r) ≤ lRegularizedLagrangian F.S b γ r := by
  unfold lRegularizedLagrangian
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (metric_inner_self_nonneg _ _ _))

theorem lagrangian_nonneg (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (γ : ℝ → M) (r : ℝ) : 0 ≤ lRegularizedLagrangian F.S b γ r := by
  have hn := (h.curvature ((sub_le_self b (sq_nonneg r)).trans hb) (γ r)).1
  exact (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg r)) hn).trans
    (potential_le (F := F) b γ r)

theorem action_nonneg (h : F.KappaSolution J κ) (hb : b ≤ 0) (γ : ℝ → M)
    (had : a ≤ d) : 0 ≤ lRegularizedAction F.S b γ a d :=
  intervalIntegral.integral_nonneg had fun r _ => lagrangian_nonneg h hb γ r

/-- The metric at the pole time controls every prefix of the curve.
No curvature operator or differential Harnack assumption is used. -/
theorem prefix_energy (h : F.KappaSolution J κ) (hb : b ≤ 0)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (ha : 0 ≤ a) (had : a ≤ d) :
    curveEnergy (F.S.metric b) γ 0 a ≤ 2*lRegularizedAction F.S b γ 0 d := by
  let g := F.S.metric b
  let e := fun r : ℝ => g.inner (γ r)
    (mfderiv 𝓘(ℝ,ℝ) I γ r (1:ℝ)) (mfderiv 𝓘(ℝ,ℝ) I γ r (1:ℝ))
  have hi : IntervalIntegrable e volume 0 a := by
    apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact integrableOn_inner_mfderiv_self_of_contMDiffOn g hγ.contMDiffOn
  have j := integrable F hb hγ 0 a
  have hj (r : ℝ) (_ : r ∈ Icc 0 a) : e r ≤ 2*lRegularizedLagrangian F.S b γ r := by
    let v := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) γ r
    have h1 := coefficient h hb r (γ r) v
    have h2 := (h.curvature ((sub_le_self b (sq_nonneg r)).trans hb) (γ r)).1
    have h3 := mul_nonneg (sq_nonneg r) h2
    change (F.S.metric b).inner (γ r) v v ≤ 2*((1/2:ℝ)*
      (F.S.metric (b-r^2)).inner (γ r) v v + 2*r^2 * F.S.scalar (b-r^2) (γ r))
    linarith only [h1,h3]
  have hq := intervalIntegral.integral_mono_on ha hi (j.const_mul 2) hj
  rw [intervalIntegral.integral_const_mul] at hq
  have hsum := lRegularizedAction_add F.S b γ 0 a d j (integrable F hb hγ a d)
  have hpos := action_nonneg h hb γ had
  change curveEnergy (F.S.metric b) γ 0 a ≤ 2*lRegularizedAction F.S b γ 0 a at hq
  linarith only [hsum,hpos,hq]

end AncientKRF.Reduced
