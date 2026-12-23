import KRFPropagation.Detect
import KRFPropagation.Visible

/-! # Local propagation on a factor without any noncollapse assumption

Adapted from H03, KRFPropagation.{Evolution,Support,Slab,Barrier,Local,Detect}.
Only the parts using the combined κ-solution argument are repeated. The
barrier, contact inequalities and first-crossing lemma are those of H03.
The scalar cap is explicit, so this applies before classifying either factor.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Factor
open Propagation
open Harnack hiding clock penalty
open Harnack.Height Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {t r : ℝ} {x : M} {f : ℝ → M → ℝ}

set_option maxHeartbeats 1100000
variable [SigmaCompactSpace M] {F : AncientFlow I M} {K a b L B T : ℝ}

private theorem scalar_heat_bk (hJ : F.Kahler J) (hB : F.HasBK J) (ht : t < 0) (x : M) :
    ScalarJet F.S t x F.S.scalar (heat F.S t x F.S.scalar) ∧
    heat F.S t x F.S.scalar ≤ 2 * (F.S.scalar t x)^2 := by
  have ht' : (Iic (0:ℝ)) ∈ 𝓝 t := Iic_mem_nhds ht
  have hd := (scalar_curvature_evolution F.S F.onPast ⟨t,ht⟩ x).hasDerivAt ht'
  constructor
  · have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F.S.scalar t) := by
      have hs := scalar_joint F.S F.onPast
      have ed : ContMDiff I (𝓘(ℝ,ℝ).prod I) ∞ (fun y : M => (t,y)) :=
        (contMDiff_const (c := t)).prodMk contMDiff_id
      have q := hs.comp_contMDiff ed (fun _ => ⟨ht,mem_univ _⟩)
      exact q
    exact ⟨regular_of_smooth _ _ hs,hd.differentiableAt.hasDerivAt,rfl⟩
  · unfold heat
    rw [hd.deriv, add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (ricci_sq (hJ t ht.le) (hB t ht.le x)) (by norm_num)

variable [ConnectedSpace M]

theorem distance_mono_bk (hJ : F.Kahler J) (hB : F.HasBK J) (o y : M)
    (ht : t ≤ b) (hb : b ≤ 0) : radius F.S o b y ≤ radius F.S o t y := by
  have m := riemannianEDistOf_antitone_of_ricci_nonnegative F.S F.onPast
    (a := t) (b := b) (fun _ u => u.2.trans hb) (fun _ u => u.2.trans_le hb)
    (by
      intro r hr y v
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ricci_nonneg (hJ r (hr.2.le.trans hb)) y (hB r (hr.2.le.trans hb) y) v) o y
  exact ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) (m ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht)

variable [NeZero (Module.finrank ℝ E)]

omit [ConnectedSpace M] in
private theorem distance_bk (hJ : F.Kahler J) (hB : F.HasBK J) (k : Cap F K) (o : M) (ht : t < 0)
    (hx : clock t ≤ radius F.S o t x) :
    ∃ φ, Raw F.S (radius F.S o) 1 (penalty (Module.finrank ℝ E) K / clock t) t x φ := by
  have hd := clock_pos ht.le
  have hr (y : M) (v : TangentSpace I y) :
      ricciTensor (F.S.metric t) y v v ≤ K^2/(clock t)^2 * (F.S.metric t).inner y v v :=
    (Radial.ricci_diag (hJ t ht.le) y (hB t ht.le y) v).trans
      (mul_le_mul_of_nonneg_right (k t ht.le y) (metric_inner_self_nonneg _ _ _))
  obtain ⟨φ,he,hs,hd',hg,hg',hu,hl⟩ :=
    exists_distance_upper_support_of_ricci_le_on_ball F.S F.onPast
      (t := t) ht (F.complete t ht.le) o hd (div_nonneg (sq_nonneg K) (sq_nonneg (clock t)))
      (fun y _ => hr y) x hx
  have hp : 0 < φ t x := by rw [he]; exact hd.trans_le hx
  have aux (s : ℝ) (y : M) (hpos : 0 < φ s y)
      (hup : riemannianEDistOf (F.S.metric s) o y ≤ ENNReal.ofReal (φ s y)) :
      radius F.S o s y ≤ φ s y :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hup).trans_eq (ENNReal.toReal_ofReal hpos.le)
  refine ⟨φ,he,?_,?_,⟨⟨hg,hg'⟩,hd'.hasDerivAt,rfl⟩,?_,?_⟩
  · filter_upwards [hs,hg.self_of_nhds.continuousAt.eventually (lt_mem_nhds hp)]
      with y hy hy'
    exact aux t y hy' (hy t)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hd'.continuousAt.eventually
      (lt_mem_nhds hp))] with s hh
    exact aux s x hh (hs.self_of_nhds s)
  · exact hu.le.trans_eq (by norm_num)
  · refine le_trans ?_ hl
    unfold penalty
    apply neg_le_neg
    field_simp
    nlinarith [sq_nonneg DifferentialGeometry.Analysis.Calculus.Cutoff.Profile.derivBound]

local notation "P" => penalty (Module.finrank ℝ E) K

private theorem lower_exists_bk (hJ : F.Kahler J) (hB : F.HasBK J) (k : Cap F K) (o : M)
    (ht : t < 0) (hb : clock t ≤ B) (hl : L*clock t ≤ B)
    (hw : 0 < front L B (radius F.S o) t x) :
    ∃ f, Lower F.S (front L B (radius F.S o)) L P t x f := by
  rcases lt_or_ge (radius F.S o t x) B with hx|hx
  · have c := radius_cont F o x ht
    have cy := c.comp (f := fun y => (t,y)) (continuous_const.prodMk continuous_id).continuousAt
    have cs := c.comp (f := fun s => (s,x)) (continuous_id.prodMk continuous_const).continuousAt
    exact near_support F.S L ht.le (penalty_nn _ _) ((clock_pos ht.le).trans_le hb) hx
      (cy.eventually (gt_mem_nhds hx)) (cs.continuousWithinAt.eventually (gt_mem_nhds hx))
  · obtain ⟨φ,hφ⟩ := distance_bk hJ hB k o ht (hb.trans hx)
    exact far_support ht.le (penalty_nn _ _) hb hl hx hw hφ

private theorem impossible_bk (hJ : F.Kahler J) (hB : F.HasBK J) (k : Cap F K) (hk : 0 < K)
    (o : M) (ht : t < 0) (ha : a < t) (hb : clock t ≤ B) (hl : L*clock t ≤ B)
    (he : L = speed P K 2)
    (hf : score F.S.scalar (front L B (radius F.S o)) t x = 1)
    (hs : ∀ r ∈ Icc a t, ∀ y, score F.S.scalar (front L B (radius F.S o)) r y ≤ 1) :
    False := by
  subst L
  have hp := positive_of_cross hf.ge
  obtain ⟨f,hf'⟩ := lower_exists_bk hJ hB k o ht hb hl hp
  rw [score,max_eq_left hp.le,←hf'.eq] at hf
  have hn := hf'.eq.symm ▸ hp
  obtain ⟨j,hd⟩ := scalar_heat_bk hJ hB ht x
  have hc := contact hf'.jet j hd hn hf
    (hf'.spatial.mono fun y hy => score_le (hs t ⟨ha.le,le_rfl⟩ y) hy)
    (by
      filter_upwards [hf'.past,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds ha)] with s h1 h2 h3
      exact score_le (hs s ⟨le_of_lt h3,le_of_lt h2⟩ x) h1)
  exact contradiction hk (by norm_num) (clock_pos ht.le) hn hf (k t ht.le x)
    hf'.upper hf'.slope hc

variable [T2Space (TangentBundle I M)]

private theorem propagate_bk (hJ : F.Kahler J) (hB : F.HasBK J) (k : Cap F K) (hk : 0 < K)
    (o : M) (hb : b < 0) (_hab : a ≤ b)
    (he : L = speed P K 2) (eB : B = L*clock a)
    (hi : ∀ y, score F.S.scalar (front L B (radius F.S o)) a y < 1) :
    ∀ s ∈ Icc a b, ∀ y, score F.S.scalar (front L B (radius F.S o)) s y < 1 := by
  have hl : 1 ≤ L := he ▸ speed_ge (penalty_nn _ _) hk.le (by norm_num)
  have hu (s : ℝ) (hs : a ≤ s) : L*clock s ≤ B := by
    rw [eB]
    exact mul_le_mul_of_nonneg_left (clock_anti hs) (by linarith)
  have hc (s : ℝ) (hs : s ∈ Icc a b) : clock s ≤ B :=
    (le_mul_of_one_le_left (clock_pos (hs.2.trans hb.le)).le hl).trans (hu s hs.1)
  by_contra! fail
  obtain ⟨t,ht,x,hf,hs⟩ := first_level _
    (fun s hs y => score_cont F o y L B (hs.2.trans_lt hb)) hi
    ((F.complete b hb.le).closedEBall_isCompact o (4*B))
    (by
      intro s hs y hy
      have bound := outside ((clock_pos (hs.2.trans hb.le)).trans_le (hc s hs))
        (hu s hs.1) (positive_of_cross hy)
      have bb := (distance_mono_bk hJ hB o y hs.2 hb.le).trans bound
      exact (ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm.trans_le
        (ENNReal.ofReal_le_ofReal bb)) fail
  exact impossible_bk hJ hB k hk o (ht.2.trans_lt hb) ht.1 (hc t ⟨ht.1.le,ht.2⟩)
    (hu t ht.1.le) he hf hs

private theorem local_lower_bk (hJ : F.Kahler J) (hB : F.HasBK J) (k : Cap F K) (hk : 0 < K)
    (o : M) (hb : b < 0) (hab : a ≤ b)
    (he : L = speed P K 2) (eB : B = L*clock a)
    (hx : radius F.S o b x ≤ B) (hr : 1 ≤ F.S.scalar b x * B^2) :
    ∃ y, radius F.S o a y ≤ 4*B ∧ 1 ≤ F.S.scalar a y * (2*B)^2 := by
  have hl : 1 ≤ L := he ▸ speed_ge (penalty_nn _ _) hk.le (by norm_num)
  have bp : 0 < B := eB.symm ▸ mul_pos (by linarith) (clock_pos (hab.trans hb.le))
  have he' : front L B (radius F.S o) b x = L*clock b+B := by
    rw [front,flat (show B⁻¹*radius F.S o b x ≤ 1 by
      rw [inv_mul_eq_div,div_le_iff₀ bp]; linarith)]
    ring
  have hn : 1 ≤ score F.S.scalar (front L B (radius F.S o)) b x := by
    apply hr.trans
    unfold score
    rw [he']
    have hv : B ≤ L*clock b+B := le_add_of_nonneg_left (mul_nonneg (by linarith) (clock_pos hb.le).le)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le (hv.trans (le_max_left _ _)) 2)
      (AncientFlow.curvature hJ hB hb.le x).1
  by_contra! no
  refine hn.not_gt (propagate_bk hJ hB k hk o hb hab he eB (fun y => ?_) b ⟨hab,le_rfl⟩ x)
  by_contra! g
  have hp := positive_of_cross g
  have hh := no y (outside bp eB.ge hp)
  apply hh.not_ge
  apply g.trans
  apply mul_le_mul_of_nonneg_left _ (AncientFlow.curvature hJ hB (hab.trans hb.le) y).1
  apply pow_le_pow_left₀ (le_max_right _ _) _ 2
  rw [max_eq_left hp.le,front,← eB]
  linarith only [mul_le_mul_of_nonneg_left (Harnack.Height.one_le
    (B⁻¹*radius F.S o a y)) bp.le]

/-- Curvature at one later point forces a lower bound on a ball at time −T.
The radius factor and scalar lower bound do not depend on the mark. -/
theorem detect_bk (hJ : F.Kahler J) (hB : F.HasBK J) (k : Cap F K) (hk : 0 < K)
    (hb : b < 0) (hr : 0 < F.S.scalar b x)
    (he : L = speed P K 2) (o : M) (h1 : 1 ≤ T) (ht : -b ≤ T)
    (hd : (radius F.S o b x)^2 ≤ T) (hR : 1/F.S.scalar b x ≤ T) :
    ∃ y, radius F.S o (-T) y < (8*L+1)*Real.sqrt T ∧
        1/(8*L^2) ≤ T*F.S.scalar (-T) y := by
  have hl : 1 ≤ L := he ▸ speed_ge (penalty_nn _ _) hk.le (by norm_num)
  let B := L * clock (-T)
  obtain ⟨hu,hv,hw,hz⟩ := scales hr hl h1 hd hR (show B = L*clock (-T) from rfl)
  obtain ⟨y,hy,hq⟩ := local_lower_bk hJ hB k hk o hb (by linarith : -T ≤ b) he
    (show B = L*clock (-T) from rfl) hu hv
  have hL : 0 < L := zero_lt_one.trans_le hl
  refine ⟨y,hy.trans_lt hw,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hn := (AncientFlow.curvature hJ hB (by linarith : -T ≤ 0) y).1
  linarith only [hq,mul_le_mul_of_nonneg_left hz hn]

end Factor
end AncientKRF
end
