import KRFIdentify.Unique
import KRFPropagation.Capture
import DifferentialGeometry.Geometry.Metric.Comparison.BufferedEmbedding
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

/-! # Pointed charts with small quadratic error realize a metric limit -/

noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
namespace AncientKRF.Identify
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : ℕ → SmoothRiemannianMetric I N}
  {p : M} {q : N} {D : ℕ → PartialDiffeomorph I I M N ∞}

/-- Only uniform metric estimates are used here. They are stable under
products even when no scalar curvature estimates are available. -/
structure Charts (g : SmoothRiemannianMetric I M) (p : M)
    (h : ℕ → SmoothRiemannianMetric I N) (q : N)
    (D : ℕ → PartialDiffeomorph I I M N ∞) : Prop where
  center : ∀ i, D i p = q
  bound : ∀ K : Set M, IsCompact K → ∀ L : ℝ, 1 < L → ∀ᶠ i in atTop,
    K ⊆ (D i).source ∧ ∀ x ∈ K, ∀ v : TangentSpace I x,
      let w := mfderiv I I (D i) x v
      (h i).inner (D i x) w w ≤ L^2 * g.inner x v v ∧
        g.inner x v v ≤ L^2 * (h i).inner (D i x) w w

omit [I.Boundaryless] [T2Space M] [T2Space N] in
theorem charts_of_close (hp : ∀ i, D i p = q)
    (hc : ∀ K : Set M, IsCompact K → ∀ ε > (0:ℝ), ∀ᶠ i in atTop,
      Volume.Close g (h i) (D i) K ε) : Charts g p h q D := by
  refine ⟨hp,?_⟩
  intro K hK L hL
  have he : 0 < L-1 := sub_pos.mpr hL
  filter_upwards [hc K hK ((L-1)/(1+(L-1))) (by positivity)] with i hi
  refine ⟨hi.1,fun x hx v => ?_⟩
  have hv := quadratic_comparison_of_relative_error (metric_inner_self_nonneg g x v)
    (metric_inner_self_nonneg (h i) (D i x) _) he ((hi.2 x hx).2 v)
  rw [show 1+(L-1) = L by ring] at hv
  exact hv

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

theorem Charts.buffer (c : Charts g p h q D) (hc : RiemannianMetricComplete g)
    (R L : ℝ) (hR : 0 < R) (hL : 1 < L) :
    ∀ᶠ i in atTop,
      (∀ y ∈ riemannianClosedBallOf (h i) q R, y ∈ (D i).target ∧
        (D i).symm y ∈ riemannianClosedBallOf g p (L*R)) ∧
      ∀ y ∈ riemannianClosedBallOf (h i) q R, ∀ z ∈ riemannianClosedBallOf (h i) q R,
        riemannianEDistOf g ((D i).symm y) ((D i).symm z) ≤
          ENNReal.ofReal L * riemannianEDistOf (h i) y z ∧
        riemannianEDistOf (h i) y z ≤
          ENNReal.ofReal L * riemannianEDistOf g ((D i).symm y) ((D i).symm z) := by
  let K := riemannianClosedBallOf g p (L*(3*R+2))
  have hk : IsCompact K := hc.closedEBall_isCompact _ _
  filter_upwards [c.bound K hk L hL] with i hi
  rw [← c.center i]
  exact inverse_distance_control_on_buffered_metric_ball g (h i) (D i) p hL.le hR.le hk hi.1
    (fun x hx v => (hi.2 x hx v).1) (fun x hx v => (hi.2 x hx v).2)

variable [ConnectedSpace M]

omit [T2Space N] in
theorem Charts.points (c : Charts g p h q D) (hc : RiemannianMetricComplete g) (x : M) :
    Bounded (fun i => riemannianEDistOf (h i)) (fun _ => q) (fun i => D i x) ∧
      ∀ᶠ i in atTop, (D i).symm (D i x) = x := by
  let R := (riemannianEDistOf g p x).toReal + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hx : riemannianEDistOf g p x < ENNReal.ofReal R :=
    (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top g p x)).mpr
      (lt_add_one _)
  have he := c.bound (riemannianClosedBallOf g p R) (hc.closedEBall_isCompact p R)
    (1+1) (by norm_num)
  refine ⟨⟨(1+1)*R,by positivity,?_⟩,?_⟩
  · filter_upwards [he] with i hi
    have hb := riemannianEDistOf_map_le_of_buffered g (h i) (D i) p hR
      (show (0:ℝ) ≤ 1 by norm_num) hi.1 (fun y hy v => (hi.2 y hy v).1) hx
    rw [c.center i] at hb
    refine hb.trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1+1)]
    exact mul_le_mul_of_nonneg_left hx.le bot_le
  · filter_upwards [he] with i hi
    exact (D i).left_inv (hi.1 hx.le)

theorem Charts.realize [T3Space M] (c : Charts g p h q D)
    (hc : RiemannianMetricComplete g) :
    letI := inducedMetricSpace g
    Nonempty (Realization (fun i => riemannianEDistOf (h i)) (fun _ => q) p) := by
  let := inducedMetricSpace g
  refine ⟨⟨fun i => (D i).symm,⟨1,zero_lt_one,?_⟩,?_,?_,?_,?_⟩⟩
  · exact Eventually.of_forall fun i => by
      change riemannianEDistOf (h i) q q ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le
  · filter_upwards [(c.points hc p).2] with i hi
    rwa [c.center i] at hi
  · exact fun x => ⟨fun i => D i x,c.points hc x⟩
  · rintro z ⟨R,hR,hz⟩
    refine ⟨_,hc.closedEBall_isCompact p (2*R),?_⟩
    filter_upwards [hz,c.buffer hc R 2 hR (by norm_num)] with i hi hh
    exact (hh.1 _ hi).2
  · rintro z w ⟨R,hR,hz⟩ ⟨S,hS,hw⟩ L hL
    filter_upwards [hz,hw,c.buffer hc (R+S) L (by positivity) hL] with i hi hj hh
    exact hh.2 (z i) (hi.trans (ENNReal.ofReal_le_ofReal (by linarith : R ≤ R+S)))
      (w i) (hj.trans (ENNReal.ofReal_le_ofReal (by linarith : S ≤ R+S)))

/-- Re-identify the targets without changing the limit or any index. -/
theorem Realization.relabel {Z W X : Type*} [MetricSpace X] {x : X}
    {δ : ℕ → Z → Z → ℝ≥0∞} {o : ℕ → Z} (b : Realization δ o x) (e : W ≃ Z) :
    Nonempty (Realization (fun i u v => δ i (e u) (e v)) (fun i => e.symm (o i)) x) := by
  let d (i : ℕ) (u v : W) := δ i (e u) (e v)
  let q' (i : ℕ) := e.symm (o i)
  have hb (z : ℕ → W) : Bounded d q' z ↔ Bounded δ o (fun i => e (z i)) := by
    simp only [Bounded,d,q',e.apply_symm_apply]
  refine ⟨⟨fun i u => b.back i (e u), (hb q').mpr ?_,?_,?_,?_,?_⟩⟩
  · simpa only [q',e.apply_symm_apply] using b.center
  · simpa only [e.apply_symm_apply] using b.pointed
  · intro y
    obtain ⟨z,hz,hy⟩ := b.onto y
    refine ⟨fun i => e.symm (z i),(hb _).mpr ?_,?_⟩
    · simpa only [e.apply_symm_apply] using hz
    · simpa only [e.apply_symm_apply] using hy
  · exact fun z hz => b.compact _ ((hb z).mp hz)
  · exact fun z w hz hw => b.control _ _ ((hb z).mp hz) ((hb w).mp hw)

end AncientKRF.Identify
end
