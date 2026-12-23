import KRFParallel.Diagonal
import KRFParallel.Stability
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-!
# The single Kähler structure on the eternal limit

At every time we use the original diagonal maps, the same filter and
the same pointwise endomorphisms. The order of quantifiers in the
last statement makes the time independence explicit.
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
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence
open AncientKRF.Parallel

theorem pulled_parallel (t : ℝ) :
    ∃ G : ℕ → SmoothRiemannianMetric (𝓡 n) (space c).M,
      MetricCInfConvergenceOnCompacts G (metric c t) (metric c t) ∧
      ∀ K : Set (space c).M, IsCompact K → ∀ᶠ i in atTop,
        ∀ x ∈ K, ParallelAt (G i) (pulledJ c i) x := by
  obtain ⟨G,hG,hp⟩ := local_pullbacks c t
  refine ⟨G,hG,?_⟩
  intro K hK
  filter_upwards [hp K hK] with i hi x hx
  obtain ⟨hk,U,ho,hs,hd,_,hm,hj⟩ := hi
  let D : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    (maps c).partialDiffeomorph (diag c i)
  exact parallel_pullback (D := D) (J := J) (g := G i) (K := pulledJ c i)
    (h := (B.term (index c i)).metric t) ho hd hm hk hj (hs hx)

theorem complex_parallel (t : ℝ) (x : (space c).M) :
    ParallelAt (metric c t) (complex c) x := by
  obtain ⟨G,hG,hp⟩ := pulled_parallel c t
  exact stable (K := pulledJ c) (J := complex c) LinearLimit.cofinal hG (complex_limit c)
    (fun K hK => (hp K hK).filter_mono LinearLimit.cofinal) x

theorem kahler (t : ℝ) : IsKahler (metric c t) (complex c) where
  square := square c
  orthogonal := orthogonal c t
  smooth Y hY x := (complex_parallel c t x Y (Eventually.of_forall hY)).1
  parallel Y hY x := (complex_parallel c t x Y (Eventually.of_forall hY)).2

theorem simultaneous :
    ∃ K : TangentJ (𝓡 n) (space c).M,
      (∀ x v, Tendsto (fun i => pulledJ c i x v) LinearLimit.L (𝓝 (K x v))) ∧
      ∀ t : ℝ, IsKahler (metric c t) K ∧ ∀ x, BKAt (metric c t) K x :=
  ⟨complex c,complex_limit c,fun t => ⟨kahler c t,bk c t⟩⟩

theorem joint_smooth : JointSmooth (family c) Set.univ :=
  (solves c).smoothMetric.metricCLMSection_contMDiffOn (Set.Subset.refl _)

theorem evolution (t : ℝ) (x : (space c).M) (u v : V c x) :
    HasDerivAt (fun s => (metric c s).inner x u v)
      (-2 * metricRicciAt (metric c t) x (vec2 u v)) t := by
  have he := (solves c).equation ⟨t,Set.mem_univ _⟩ x u v
  exact hasDerivWithinAt_univ.mp he

/-- Restricting to ancient times preserves the metric family and the
one-sided derivative at the terminal time. -/
def ancient : AncientFlow (𝓡 n) (space c).M where
  S := family c
  complete t _ := ⟨complete c t⟩
  smooth := (joint_smooth c).restrict (Set.subset_univ _)
  equation t _ x u v := (evolution c t x u v).hasDerivWithinAt

theorem kappa : (ancient c).KappaSolution (complex c) κ where
  kahler t _ := kahler c t
  bk t _ := bk c t
  bounded := ⟨2 * (n : ℝ)^2, by positivity, fun t _ x => bounded c t x⟩
  nc t _ := noncollapsed c t

end Eternal
end AncientKRF
