import KRFPropagation.Tail

/-! # Replacing the terminal segment of a comparison curve -/
noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal Interval
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Comparison
namespace AncientKRF.Reduced
set_option maxHeartbeats 1300000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ b K a d T : ℝ} {γ : ℝ → M}

open Harnack.Height
variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)] {s δ : ℝ}


/-- Dynamic programming for the original flow. All comparison curves
are smooth, so no assertion about differentiability of a cut point is used. -/
theorem join_tail (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ha : s/2 ≤ a) (has : a < s) (p z y : M) :
    lCost F.S b p y (s^2) ≤ lCost F.S b p z (a^2) +
      ((radius F.S z (b-s^2) y)^2/(2*(s-a)) + 8*K^2*(s-a)) := by
  have ha' := (half_pos hs).trans_le ha
  let g := F.S.metric (b-s^2)
  let R := (riemannianEDistOf g z y).toReal+1
  have hR : riemannianEDistOf g z y < ENNReal.ofReal R :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
      (lt_add_one _)
  have htop := (sub_le_self b (sq_nonneg s)).trans hb
  have hmc (r : ℝ) (hr : r ∈ Ioo a s) (x : M) (_ : x ∈ riemannianClosedBallOf g z R)
      (v : TangentSpace I x) :
      (F.S.metric (b-r^2)).inner x v v ≤ 1 * g.inner x v v := by
    rw [one_mul]
    have hu := sub_le_sub_left (pow_le_pow_left₀ (ha'.trans hr.1).le hr.2.le 2) b
    exact inner_mono h x v htop ((sub_le_self b (sq_nonneg r)).trans hb) hu
  obtain ⟨α,hα,hz,hy,_,hu⟩ := exists_lRegularizedAction_le_of_compact_ball F.S F.onPast b
    g z y has hR ((F.complete _ htop).closedEBall_isCompact _ _)
    (fun r _ => (sub_le_self b (sq_nonneg r)).trans hb) hmc
    (fun r hr x _ => slab_scalar k hb hs ha
      (sub_le_sub_left (pow_le_pow_left₀ ha'.le hr.1.le 2) b) x)
  obtain ⟨L,_,hc⟩ := curvature_sq h.bounded
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have hj := lCost_le_add_lRegularizedAction_of_curvature_bound_on_carrier
    F.S F.onPast (L^2) b ha' has (fun _ ht => ht.2.trans hb)
    (fun t ht => hc t (ht.2.trans hb)) p α (hα.of_le (by simp))
  rw [hz,hy] at hj
  rw [one_mul] at hu
  refine hj.trans (add_le_add le_rfl (hu.trans (add_le_add le_rfl ?_)))
  have hcub : s^3-a^3 ≤ 3*s^2*(s-a) := by
    have hn := mul_nonneg (sq_nonneg (s-a)) (show 0 ≤ 2*s+a by linarith)
    linarith only [hn]
  calc
    _ ≤ (2*(4*K^2/s^2)/3)*(3*s^2*(s-a)) :=
      mul_le_mul_of_nonneg_left hcub (by positivity)
    _ = _ := by field_simp; ring

/-- Control the cost of a replacement without choosing a minimizing path. -/
theorem replace_tail (h : F.KappaSolution J κ) (k : Propagation.Cap F K)
    (hb : b ≤ 0) (hs : 0 < s) (ha : s/2 ≤ a) (has : a < s)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I 1 γ) (y : M) :
    lCost F.S b (γ 0) y (s^2) ≤ lRegularizedAction F.S b γ 0 a +
      ((radius F.S (γ a) (b-s^2) y)^2/(2*(s-a)) + 8*K^2*(s-a)) := by
  have hn : ∀ t ∈ Icc 0 (a^2), ∀ z, 0 ≤ F.S.scalar (b-t) z :=
    fun _ ht z => (h.curvature ((sub_le_self _ ht.1).trans hb) z).1
  have hc := lCost_le_lRegularizedAction_of_scalar_nonneg F.S (sq_nonneg a) hn γ hγ
  rw [Real.sqrt_sq ((half_pos hs).le.trans ha)] at hc
  exact (join_tail h k hb hs ha has (γ 0) (γ a) y).trans (add_le_add hc le_rfl)

end AncientKRF.Reduced
