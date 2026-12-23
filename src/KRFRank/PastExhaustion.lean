import KRFRank.PastData

/-! # Distance barriers for paired tests before a finite terminal time -/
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

namespace Harnack.Past
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)
variable [SigmaCompactSpace M]

open Height
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter Jets DifferentialGeometry.Analysis.Parabolic
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family
variable [ConnectedSpace M]

omit [BoundarylessManifold I M] in
theorem scaled_cont (h : DataOnPast S J) (o : M) (a Λ : ℝ) :
    Continuous (fun p : ℝ × M => scaled S o a Λ p.1 p.2) := by
  have c : Continuous (fun p : ℝ × M => riemannianEDistOf (S.metric p.1) o p.2) := by
    have hc : ContinuousOn (fun p : ℝ × M => riemannianEDistOf (S.metric p.1) o p.2)
        (Iic 0 ×ˢ univ) :=
      Comparison.continuousOn_riemannianEDistOf S.metric ordConnected_Iic
        h.solution.smoothMetric.metricTensor_cont (fun t _ => h.complete t) o
    have hm : Continuous (fun p : ℝ × M => (min p.1 0,p.2)) := by fun_prop
    have hd := hc.comp_continuous hm (fun p => ⟨show min p.1 0 ≤ (0:ℝ) from min_le_right _ _,mem_univ _⟩)
    simpa only [Function.comp_def,h.stopped] using hd
  have hc : Continuous (fun p : ℝ × M => radius S o p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    have he := ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top (S.metric p.1) o p.2)
    exact ContinuousAt.comp (f := fun q : ℝ × M => riemannianEDistOf (S.metric q.1) o q.2)
      he (c.continuousAt (x := p))
  have hd : Continuous (fun p : ℝ × M => Real.exp (Λ*(p.1-a))) := by fun_prop
  exact hd.mul hc

theorem radius_le (h : DataOnPast S J) (o : M) {a b s Λ : ℝ}
    (hl : 0 ≤ Λ) (ha : a ≤ s) (hb : s ≤ b) (hb' : b < 0) (x : M) :
    radius S o b x ≤ scaled S o a Λ s x := by
  have m := riemannianEDistOf_antitone_of_ricci_nonnegative S h.solution
    (a := s) (b := b) (fun _ ht => ht.2.trans hb'.le) (fun _ ht => ht.2.trans_le hb'.le) (by
      intro r _ y v
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ricci_nonneg (h.kahler r) y (h.bk r y) v) o x
  have r : radius S o b x ≤ radius S o s x := ENNReal.toReal_mono
    (riemannianEDistOf_ne_top _ _ _) (m ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb)
  exact r.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg
    (Real.one_le_exp_iff.mpr (mul_nonneg hl (sub_nonneg.mpr ha))))

theorem compact [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] (h : DataOnPast S J)
    (o : M) (a b : ℝ) (hb : b < 0) {Λ : ℝ} (hl : 0 ≤ Λ) (c d : ℝ) (hc : a < c) :
    IsCompact {p : ℝ × M | p.1 ∈ Icc c b ∧ height S o a Λ p.1 p.2 ≤ d} := by
  have k := (h.complete b).closedEBall_isCompact o (d+1)
  have hn : Continuous (fun p : ℝ × M => height S o a Λ p.1 p.2) :=
    profile_cont.comp (scaled_cont h o a Λ)
  refine ((isCompact_Icc : IsCompact (Icc c b)).prod k).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le hn continuous_const)) ?_
  intro p hp
  have hd := (radius_le h o hl (hc.le.trans hp.1.1) hp.1.2 hb p.2).trans
    ((controls _).trans (add_le_add hp.2 le_rfl))
  exact ⟨hp.1,(ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hd)⟩

variable [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem calabi (h : DataOnPast S J) (o : M) (a K : ℝ)
    (hk : ∀ t x, rmNorm (S.metric t) x ≤ K)
    {s T : ℝ} (h0 : 0 < s) (h1 : s < T) (hT : T+a < 0) (x : M)
    (hx : 1 ≤ scaled S o a (rate E K) (s+a) x) :
    let Λ := rate E K
    let D := Real.exp (Λ*T)
    ∃ φ, Raw S (scaled S o a Λ) D (distanceCost N Λ D) (s+a) x φ := by
  let Λ := rate E K
  let D := Real.exp (Λ*T)
  have ht := h0.trans h1
  have hu : 1 ≤ Real.exp (Λ*s) * radius S o (s+a) x := by
    simpa only [scaled,add_sub_cancel_right] using hx
  have hox : o ≠ x := by
    intro e
    subst x
    simp [radius,riemannianEDistOf_self] at hu
    exact one_pos.not_ge hu
  have hc : RiemannianMetricComplete ((S.timeShift a).metric 0) := by
    rw [SolutionFamily.timeShift_metric,zero_add]
    exact h.complete _
  obtain ⟨f,hf,hn,hd,hg,hg',hs,hl⟩ :=
    exists_scaled_distance_calabi_upper_support_of_solution (S.timeShift a)
      (isSolutionOn_timeShift h.solution a) o ht (fun r hr => show r+a ≤ 0 by linarith [hr.2])
      (fun r hr => show r+a < 0 by linarith [hr.2]) hc (sq_nonneg K) (fun r _ y => curvature S a K hk r y)
      ⟨h0.le,h1.le⟩ h0 x (riemannianEDistOf_ne_top _ _ _) hox
  have hsup := split_support (u := scaled S o a Λ) (a := a) (x := x)
    (f := f) h0 h1 (by
      filter_upwards [hn] with q hq
      rw [scaled,add_sub_cancel_right]
      exact hq)
  have j := shift_jet S a h0 h1 x f hd ⟨hg,hg'⟩
  have hl0 : 0 ≤ Λ := by unfold Λ rate; positivity
  have he : Real.exp (Λ*s) ≤ D :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1.le hl0)
  refine ⟨back a f,?_,hsup.1,hsup.2,⟨j.reg,j.eqn.1,rfl⟩,?_,?_⟩
  · rw [back,scaled,add_sub_cancel_right]
    exact hf
  · rw [back,add_sub_cancel_right]
    have hh : Real.exp (2*Λ*s) ≤ D^2 := by
      rw [show 2*Λ*s = Λ*s + Λ*s by ring,Real.exp_add,← sq]
      exact pow_le_pow_left₀ (Real.exp_pos _).le he 2
    exact hs.trans hh
  · rw [j.eqn.2]
    exact (distance_bound (Λ := Λ) (n := N) (by positivity) (Real.exp_pos _) he hu).trans hl

variable [T2Space (TangentBundle I M)]

theorem exhaustion (h : DataOnPast S J) (o : M) {a b : ℝ} (hb : b < 0) :
    ∃ ρ K, Exhaustion S ρ K a b := by
  obtain ⟨K,_,hk⟩ := h.bounded
  let Λ := rate E K
  let T := b-a-b/2
  let D := Real.exp (Λ*T)
  let A := distanceCost (Module.finrank ℝ E : ℝ) Λ D
  have hc := scaled_cont h o a Λ
  have hd : 0 ≤ D := (Real.exp_pos _).le
  have ha : 0 ≤ A := distanceCost_nn (by positivity) hd
  have hΛ : 0 ≤ Λ := by unfold Λ rate; positivity
  refine ⟨height S o a Λ,Height.cost D A,Height.cost_nn _ ha,fun _ _ _ => one_le _,
    compact h o a b hb hΛ,fun _ _ => (profile_cont.comp hc).continuousAt,?_⟩
  intro t ht x
  rcases lt_or_ge (scaled S o a Λ t x) 1 with hlt|hge
  · exact ⟨_,low_support S D ha hlt (hc.continuousAt (x := (t,x)))⟩
  have ht0 := sub_pos.mpr ht.1
  have ht1 : t-a < T := by unfold T; linarith [ht.2]
  have hw := calabi h o a K hk ht0 ht1 (by unfold T; linarith) x
  rw [sub_add_cancel] at hw
  obtain ⟨φ,hφ⟩ := hw hge
  exact ⟨_,high_support ha hge hφ⟩

end Harnack.Past
end AncientKRF
end
