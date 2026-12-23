import KRFEternal.Convergence
import KRFAdvanced.Ricci
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricComparison

/-!
# Estimates inherited by the eternal real limit

Neither a complex structure nor noncollapsing on the limit is an input.
Ricci nonnegativity is a closed condition on the pulled-back tensors.
The norm estimate uses C² convergence and the sharp limit of the scalar
upper bounds in the normalized sequence.
-/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits

set_option maxHeartbeats 1600000
universe u
namespace AncientKRF
namespace Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Blowups F J κ 1)

variable {B} (c : Seed B)

theorem rm_converges (t : ℝ) (x : (space c).M) :
    Tendsto (fun i => rmNorm ((B.term (index c i)).metric t) (compare c i x))
      atTop (𝓝 (rmNorm (metric c t) x)) := by
  obtain ⟨j,hj⟩ := covers t
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (((row c j).riemann t hj x).comp hf.tendsto_atTop)
  let val := fun k => rmNorm ((B.term (c.compactness.subseq k)).metric t) ((maps c).map k x)
  exact congrArg val (he i).symm

theorem scalar_converges (t : ℝ) (x : (space c).M) :
    Tendsto (fun i => (B.term (index c i)).scalar t (compare c i x))
      atTop (𝓝 (metricScalarAt (metric c t) x)) := by
  obtain ⟨j,hj⟩ := covers t
  obtain ⟨C,φ,_,H,h⟩ := smooth_tail c j
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (H.scalar_converges t hj x)
  let f : (space c).M → M := H.spatial.maps.map i
  have hm : f = compare c (i+j) := (h i).2.2.2
  change (C.term (φ i)).scalar t (f x) = (B.term (index c (i+j))).scalar t (compare c (i+j) x)
  rw [(h i).2.2.1, hm]

theorem pinching (t : ℝ) (x : (space c).M) :
    rmNorm (metric c t) x ≤ 2 * (n : ℝ)^2 * metricScalarAt (metric c t) x := by
  apply le_of_tendsto_of_tendsto (rm_converges c t x)
    ((scalar_converges c t x).const_mul (2 * (n : ℝ)^2))
  obtain ⟨N,hN⟩ := exists_nat_gt |t|
  filter_upwards [eventually_ge_atTop N] with i hi
  have hti : |t| ≤ 1 + (index c i : ℝ) := by
    have h : (N : ℝ) ≤ index c i := by exact_mod_cast hi.trans ((increasing c).id_le i)
    linarith
  have est := (pointwise_pinching ((B.window (index c i)).kahler t hti) (compare c i x)
    ((B.window (index c i)).bk t hti (compare c i x))).2
  rw [finrank_euclideanSpace_fin] at est
  exact est

theorem bounded (t : ℝ) (x : (space c).M) :
    rmNorm (metric c t) x ≤ 2 * (n : ℝ)^2 := by
  exact (pinching c t x).trans (mul_le_of_le_one_right (by positivity) (scalar_bounds c t x).2)

theorem nonflat : metricRm04At (metric c 0) (space c).basepoint ≠ 0 := by
  intro h
  have hz := metricScalarAt_eq_zero_of_metricRm04At_eq_zero (metric c 0) (space c).basepoint h
  exact zero_ne_one (hz.symm.trans (normalized c))

theorem ricci (t : ℝ) (x : (space c).M) (v : TangentSpace (𝓡 n) x) :
    0 ≤ metricRicciAt (metric c t) x (vec2 v v) := by
  obtain ⟨j,hj⟩ := covers t
  obtain ⟨C,φ,_,H,_⟩ := smooth_tail c j
  refine ge_of_tendsto (H.ricci_converges t hj x v v) (Eventually.of_forall fun i => ?_)
  have ht := Blowups.on_window (positive j) (φ i) hj
  let f : (space c).M → M := H.spatial.maps.map i
  exact ricci_nonneg ((C.window (φ i)).kahler t ht) (f x) ((C.window (φ i)).bk t ht (f x))
    (mfderiv (𝓡 n) (𝓡 n) f x v)

theorem metric_antitone {s t : ℝ} (hst : s ≤ t) (x : (space c).M) (v : TangentSpace (𝓡 n) x) :
    (metric c t).inner x v v ≤ (metric c s).inner x v v := by
  have h := DifferentialGeometry.RicciFlow.metric_inner_antitoneOn_of_ricci_nonnegative
    (family c) (solves c) (a := s) (b := t) (fun _ _ => Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (by
      intro u _ y w
      rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
      exact ricci c u y w) x v
  exact h ⟨le_rfl,hst⟩ ⟨hst,le_rfl⟩ hst

theorem distance_antitone {s t : ℝ} (hst : s ≤ t) (x y : (space c).M) :
    riemannianEDistOf (metric c t) x y ≤ riemannianEDistOf (metric c s) x y := by
  rw [edistOf_iInf, edistOf_iInf]
  exact iInf_mono fun _ => iInf_mono fun _ => MeasureTheory.lintegral_mono fun _ =>
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (metric_antitone c hst _ _))

end Eternal
end AncientKRF
