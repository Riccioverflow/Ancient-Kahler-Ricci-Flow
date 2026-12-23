import KRFHeight.Profile
import KRFLocal.Charts
import DifferentialGeometry.Geometry.Comparison.DistanceFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.Monotonicity
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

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

namespace Harnack.Height
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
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

variable [SigmaCompactSpace M] [ConnectedSpace M]

def radius (S : SolutionFamily (I := I) (M := M)) (o : M) (s : ℝ) (x : M) : ℝ :=
  (riemannianEDistOf (S.metric s) o x).toReal

def scaled (S : SolutionFamily (I := I) (M := M)) (o : M) (a Λ s : ℝ) (x : M) : ℝ :=
  Real.exp (Λ*(s-a)) * radius S o s x

def height (S : SolutionFamily (I := I) (M := M)) (o : M) (a Λ s : ℝ) (x : M) :=
  profile (scaled S o a Λ s x)

omit [BoundarylessManifold I M] in
theorem scaled_cont (h : EternalKappaSolution S J κ) (o : M) (a Λ : ℝ) :
    Continuous (fun p : ℝ × M => scaled S o a Λ p.1 p.2) := by
  have c : Continuous (fun p : ℝ × M => riemannianEDistOf (S.metric p.1) o p.2) := by
    apply continuousOn_univ.mp
    rw [← univ_prod_univ]
    exact Comparison.continuousOn_riemannianEDistOf S.metric ordConnected_univ
      h.solution.smoothMetric.metricTensor_cont (fun t _ => h.complete t) o
  have hc : Continuous (fun p : ℝ × M => radius S o p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    intro p
    have he := ENNReal.continuousAt_toReal (riemannianEDistOf_ne_top (S.metric p.1) o p.2)
    exact ContinuousAt.comp (f := fun q : ℝ × M => riemannianEDistOf (S.metric q.1) o q.2)
      he (c.continuousAt (x := p))
  have hd : Continuous (fun p : ℝ × M => Real.exp (Λ*(p.1-a))) := by fun_prop
  exact hd.mul hc

theorem radius_le (h : EternalKappaSolution S J κ) (o : M) {a b s Λ : ℝ}
    (hl : 0 ≤ Λ) (ha : a ≤ s) (hb : s ≤ b) (x : M) :
    radius S o b x ≤ scaled S o a Λ s x := by
  have m := riemannianEDistOf_antitone_of_ricci_nonnegative S h.solution
    (a := s) (b := b) (subset_univ _) (subset_univ _) (by
      intro r _ y v
      rw [← metricRicciAt_apply_eq_ricciTensor]
      exact ricci_nonneg (h.kahler r) y (h.bk r y) v) o x
  have r : radius S o b x ≤ radius S o s x := ENNReal.toReal_mono
    (riemannianEDistOf_ne_top _ _ _) (m ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb)
  exact r.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg
    (Real.one_le_exp_iff.mpr (mul_nonneg hl (sub_nonneg.mpr ha))))

theorem compact [NeZero (Module.finrank ℝ E)] [T2Space (TangentBundle I M)] (h : EternalKappaSolution S J κ)
    (o : M) (a b : ℝ) {Λ : ℝ} (hl : 0 ≤ Λ) (c d : ℝ) (hc : a < c) :
    IsCompact {p : ℝ × M | p.1 ∈ Icc c b ∧ height S o a Λ p.1 p.2 ≤ d} := by
  have k := (h.complete b).closedEBall_isCompact o (d+1)
  have hn : Continuous (fun p : ℝ × M => height S o a Λ p.1 p.2) :=
    profile_cont.comp (scaled_cont h o a Λ)
  refine ((isCompact_Icc : IsCompact (Icc c b)).prod k).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le hn continuous_const)) ?_
  intro p hp
  have hd := (radius_le h o hl (hc.le.trans hp.1.1) hp.1.2 p.2).trans
    ((controls _).trans (add_le_add hp.2 le_rfl))
  exact ⟨hp.1,(ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hd)⟩

end Harnack.Height
end AncientKRF
