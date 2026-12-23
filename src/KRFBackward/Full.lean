import KRFBackward.Kahler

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
namespace Backward
open scoped Eternal
variable {n : ℕ} [NeZero n]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  (B : Train F J κ)

variable {B} (c : Seed B)
set_option maxHeartbeats 1000000

/-- Return to the time convention of Theorem 3.3. The original metrics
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

/-- An ordinary subsequence for the metric, one fixed J for all negative times,
and exactly the original noncollapsing constant. -/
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
  kahler : ∀ s < 0, IsKahler ((limit c).metric s) (complex c)
  bk : ∀ s < 0, ∀ x, BKAt ((limit c).metric s) (complex c) x
  nc : ∀ s < 0, SliceNoncollapsed ((limit c).metric s) κ
  complex_limit : ∀ x v, Tendsto (fun i => pulledJ c i x v) LinearLimit.L (𝓝 (complex c x v))
  scalar : Tendsto (fun i => B.T (index c i) * F.S.scalar (-B.T (index c i)) (B.p (index c i)))
      atTop (𝓝 ((limit c).scalar (-1) (space c).basepoint))

theorem full : CompleteLimit c :=
  ⟨c.targetConn,increasing c,B.large.comp (increasing c).tendsto_atTop,centered c,
    smooth_on_compacts c,smooth_tail c,solves_original c,
    fun s hs => ⟨complete c (s+1) (time_shift hs)⟩,
    fun _ hs => curvature c hs, fun s hs => kahler c (s+1) (time_shift hs),
    fun s hs => bk c (s+1) (time_shift hs), fun s hs => noncollapsed c (s+1) (time_shift hs),
    complex_limit c, marked c⟩

theorem blowdown [ConnectedSpace M] (h : F.KappaSolution J κ) {T : ℕ → ℝ}
    (hp : ∀ i, 0 < T i) (ht : Tendsto T atTop atTop) (p : ℕ → M) :
    ∃ c : Seed (train h hp ht p), CompleteLimit c := by
  obtain ⟨d⟩ := seed_exists (train h hp ht p)
  exact ⟨d,full d⟩

end Backward
end AncientKRF
