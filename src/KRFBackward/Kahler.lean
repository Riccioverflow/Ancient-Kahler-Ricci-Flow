import KRFBackward.Models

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
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
open AncientKRF.Parallel

theorem pulled_parallel (t : ℝ) (ht : t < 1) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) (space c).M,
      MetricCInfConvergenceOnCompacts G (metric c t) (metric c t) ∧
      ∀ K : Set (space c).M, IsCompact K → ∀ᶠ i in atTop,
        ∀ x ∈ K, ParallelAt (G i) (pulledJ c i) x := by
  obtain ⟨G,hG,hp⟩ := local_pullbacks c t ht
  refine ⟨G,hG,?_⟩
  intro K hK
  filter_upwards [hp K hK] with i hi x hx
  obtain ⟨hk,U,ho,hs,hd,_,hm,hj⟩ := hi
  let D : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    (maps c).partialDiffeomorph (diag c i)
  exact parallel_pullback (D := D) (J := J) (g := G i) (K := pulledJ c i)
    (h := (B.term (index c i)).metric t) ho hd hm hk hj (hs hx)

theorem complex_parallel (t : ℝ) (ht : t < 1) (x : (space c).M) :
    ParallelAt (metric c t) (complex c) x := by
  obtain ⟨G,hG,hp⟩ := pulled_parallel c t ht
  exact stable (K := pulledJ c) (J := complex c) LinearLimit.cofinal hG (complex_limit c)
    (fun K hK => (hp K hK).filter_mono LinearLimit.cofinal) x

theorem kahler (t : ℝ) (ht : t < 1) : IsKahler (metric c t) (complex c) where
  square := square c
  orthogonal := orthogonal c t ht
  smooth Y hY x := (complex_parallel c t ht x Y (Eventually.of_forall hY)).1
  parallel Y hY x := (complex_parallel c t ht x Y (Eventually.of_forall hY)).2

theorem simultaneous :
    ∃ K : TangentJ (𝓡 n) (space c).M,
      (∀ x v, Tendsto (fun i => pulledJ c i x v) LinearLimit.L (𝓝 (K x v))) ∧
      ∀ t < 1, IsKahler (metric c t) K ∧ ∀ x, BKAt (metric c t) K x :=
  ⟨complex c,complex_limit c,fun t ht => ⟨kahler c t ht,bk c t ht⟩⟩

theorem joint_smooth : JointSmooth (family c) (Set.Iio 1) :=
  (solves c).smoothMetric.metricCLMSection_contMDiffOn (Set.Subset.refl _)

theorem evolution (t : ℝ) (ht : t < 1) (x : (space c).M) (u v : V c x) :
    HasDerivAt (fun s => (metric c s).inner x u v)
      (-2 * metricRicciAt (metric c t) x (vec2 u v)) t := by
  have he := (solves c).equation ⟨t,ht⟩ x u v
  exact he.hasDerivAt (Iio_mem_nhds ht)


end Backward
end AncientKRF
