import FullKRF.RealStage
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Subsequence compactness for Lemma 2.9(ii)

Adapted from H03 KRFBackward.Consequences, Bisection and Full. Here the limit
retains weak PIC₂. Identifying a shrinking soliton is a separate assertion. -/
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
namespace RealBackward
open scoped Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  (B : Train F κ)

variable {B} (c : Seed B)

theorem rm_converges (t : ℝ) (ht : t < 1) (x : (space c).M) :
    Tendsto (fun i => rmNorm ((B.term (index c i)).metric t) (compare c i x))
      atTop (𝓝 (rmNorm (metric c t) x)) := by
  obtain ⟨j,hj⟩ := covers t ht
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (((row c j).riemann t hj x).comp hf.tendsto_atTop)
  let val := fun k => rmNorm ((B.term (c.compactness.subseq k)).metric t) ((maps c).map k x)
  exact congrArg val (he i).symm

theorem scalar_converges (t : ℝ) (ht : t < 1) (x : (space c).M) :
    Tendsto (fun i => (B.term (index c i)).scalar t (compare c i x))
      atTop (𝓝 (metricScalarAt (metric c t) x)) := by
  obtain ⟨j,hj⟩ := covers t ht
  obtain ⟨C,φ,_,H,h⟩ := smooth_tail c j
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_) (H.scalar_converges t hj x)
  let f : (space c).M → M := H.spatial.maps.map i
  have hm : f = compare c (i+j) := (h i).2.2.2
  change (C.term (φ i)).scalar t (f x) = (B.term (index c (i+j))).scalar t (compare c (i+j) x)
  rw [(h i).2.2.1, hm]

theorem bounded (t : ℝ) (ht : t < 1) (x : (space c).M) :
    rmNorm (metric c t) x ≤ B.C / (1-t) := by
  apply le_of_tendsto (rm_converges c t ht x)
  exact Eventually.of_forall fun i => B.curvature (index c i) t ht (compare c i x)

theorem at_mark :
    Tendsto (fun i => B.T (index c i) * F.S.scalar (-B.T (index c i)) (B.p (index c i)))
      atTop (𝓝 (metricScalarAt (metric c 0) (space c).basepoint)) := by
  refine (scalar_converges c 0 zero_lt_one (space c).basepoint).congr'
    (Eventually.of_forall (fun i => ?_))
  rw [centered,Train.term,F.dilate_scalar,zero_sub,mul_neg_one]

abbrev V (x : (space c).M) := TangentSpace (𝓡 n) x

theorem tensor_limit (t : ℝ) (ht : t < 1) (x : (space c).M) (u v w z : V c x) :
    Tendsto (fun i => pullTensor c (diag c i) t x u v w z)
      atTop (𝓝 (paperRm (metric c t) x u v w z)) := by
  obtain ⟨j,hj⟩ := covers t ht
  obtain ⟨f,hf,he⟩ := factor c j
  rw [metric_eq c j hj]
  apply (tendsto_add_atTop_iff_nat j).mp
  refine Tendsto.congr' (Eventually.of_forall fun i => ?_)
    (((row c j).tensor t hj x u v w z).comp hf.tendsto_atTop)
  exact congrArg (fun k => pullTensor c k t x u v w z) (he i).symm

theorem pic (t : ℝ) (ht : t < 1) (x : (space c).M) :
    Paper.PIC2 (paperRm (metric c t) x) := by
  apply Paper.PIC2.closed (A := fun i => pullTensor c (diag c i) t x)
  · intro i
    let D := (mfderiv (𝓡 n) (𝓡 n) (compare c i) x).toLinearMap
    exact (B.pic (index c i) ht (compare c i x)).pull D
  · exact tensor_limit c t ht x

theorem joint_smooth : JointSmooth (family c) (Set.Iio 1) :=
  (solves c).smoothMetric.metricCLMSection_contMDiffOn (Set.Subset.refl _)

theorem evolution (t : ℝ) (ht : t < 1) (x : (space c).M) (u v : V c x) :
    HasDerivAt (fun s => (metric c s).inner x u v)
      (-2 * metricRicciAt (metric c t) x (vec2 u v)) t := by
  have he := (solves c).equation ⟨t,ht⟩ x u v
  exact he.hasDerivAt (Iio_mem_nhds ht)


/-- Return to the time convention of Lemma 2.9(ii). The original metrics
are seen at times Tᵢ s with s < 0. -/
def limit : SolutionFamily (I := 𝓡 n) (M := (space c).M) :=
  ⟨fun s => metric c (s+1)⟩

theorem time_shift {s : ℝ} (hs : s < 0) : s+1 < 1 := by linarith

theorem smooth : JointSmooth (limit c) (Set.Iio 0) := by
  let f := fun p : ℝ × (space c).M => (p.1+1,p.2)
  have hf : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡 n)) (𝓘(ℝ,ℝ).prod (𝓡 n)) ∞ f :=
    (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
  exact ContMDiffOn.comp (joint_smooth c) hf.contMDiffOn
    (fun _ hp => ⟨time_shift hp.1,Set.mem_univ _⟩)

theorem equation {s : ℝ} (hs : s < 0) (x : (space c).M) (u v : V c x) :
    HasDerivAt (fun t => ((limit c).metric t).inner x u v)
      (-2 * metricRicciAt ((limit c).metric s) x (vec2 u v)) s :=
  (evolution c (s+1) (time_shift hs) x u v).comp_add_const s 1

theorem solves_original : RicciFlow.IsSolutionOn (limit c)
    (RealTimeInterval.infiniteOpen 0 (-1) (by norm_num)) := by
  apply RicciFlow.isSolutionOn_of_joint_metric
    (RealTimeInterval.infiniteOpen 0 (-1) (by norm_num))
    (uniqueDiffOn_Iio 0) (limit c).metric (smooth c)
  intro t ht x v w
  rw [← metricRicciAt_apply_eq_ricciTensor]
  exact (equation c ht x v w).hasDerivWithinAt

theorem curvature {s : ℝ} (hs : s < 0) (x : (space c).M) :
    rmNorm ((limit c).metric s) x ≤ B.C / (-s) := by
  have e := bounded c (s+1) (time_shift hs) x
  rw [show 1-(s+1) = -s by ring] at e
  exact e

theorem marked :
    Tendsto (fun i => B.T (index c i) * F.S.scalar (-B.T (index c i)) (B.p (index c i)))
      atTop (𝓝 ((limit c).scalar (-1) (space c).basepoint)) := by
  change Tendsto _ _ (𝓝 (metricScalarAt (metric c (-1+1)) (space c).basepoint))
  rw [neg_add_cancel]
  exact at_mark c

/-- Space-time convergence and the estimates inherited by the limit. -/
structure CompleteLimit : Prop where
  connected : ConnectedSpace (space c).M
  mono : StrictMono (index c)
  scales : Tendsto (fun i => B.T (index c i)) atTop atTop
  maps_base : ∀ i, compare c i (space c).basepoint = B.p (index c i)
  smooth_convergence : SmoothOnCompacts c
  pointed_windows : ∀ j, SmoothTail c j
  solution : RicciFlow.IsSolutionOn (limit c) (RealTimeInterval.infiniteOpen 0 (-1) (by norm_num))
  complete : ∀ s < 0, RiemannianMetricComplete ((limit c).metric s)
  cap : ∀ s < 0, ∀ x, rmNorm ((limit c).metric s) x ≤ B.C / (-s)
  pic : ∀ s < 0, ∀ x, Paper.PIC2 (paperRm ((limit c).metric s) x)
  nc : ∀ s < 0, SliceNoncollapsed ((limit c).metric s) κ
  scalar : Tendsto (fun i => B.T (index c i) * F.S.scalar (-B.T (index c i)) (B.p (index c i)))
      atTop (𝓝 ((limit c).scalar (-1) (space c).basepoint))

theorem full : CompleteLimit c :=
  ⟨c.targetConn,increasing c,B.large.comp (increasing c).tendsto_atTop,centered c,
    smooth_on_compacts c,smooth_tail c,solves_original c,
    fun s hs => ⟨complete c (s+1) (time_shift hs)⟩,
    fun _ hs => curvature c hs, fun s hs => pic c (s+1) (time_shift hs),
    fun s hs => noncollapsed c (s+1) (time_shift hs),
    marked c⟩

theorem blowdown [ConnectedSpace M] (h : Paper.RealKappa F κ) (hi : F.IsTypeI) {T : ℕ → ℝ}
    (hp : ∀ i, 0 < T i) (ht : Tendsto T atTop atTop) (p : ℕ → M) :
    ∃ c : Seed (train h hi hp ht p), CompleteLimit c := by
  obtain ⟨d⟩ := seed_exists (train h hi hp ht p)
  exact ⟨d,full d⟩

end RealBackward
end AncientKRF
end
