import FullKRF.QuarterZoom
import KRFParallel.Pullback
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
import DifferentialGeometry.Geometry.Metric.Restriction.Ball
import DifferentialGeometry.Geometry.Measure.RiemannianVolume.RestrictOpen
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction

/-! # Kähler structure and the local curvature condition on open submanifolds -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open TopologicalSpace

def restrictComplex (J : TangentJ (𝓡 n) M) (U : Opens M) : TangentJ (𝓡 n) U :=
  fun x => J x.val

omit [SigmaCompactSpace M] in
theorem open_kahler (h : IsKahler G J) (U : Opens M) [Nonempty U] :
    IsKahler (G.restrictOpen U) (restrictComplex J U) := by
  let : Nonempty M := Nonempty.map (Subtype.val : U → M) inferInstance
  have hd := isLocalDiffeomorph_subtype_val (I := 𝓡 n) U
  obtain ⟨D,hD,_,hf⟩ := DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn
    isOpen_univ (hd.isLocalDiffeomorphOn univ) Subtype.val_injective.injOn
  have hpar (x : U) : Parallel.ParallelAt (G.restrictOpen U) (restrictComplex J U) x := by
    refine Parallel.parallel_pullback (D := D) isOpen_univ hD.ge ?_ h ?_ (mem_univ x)
    · intro y _ v w
      rw [hf,mfderiv_subtype_val_apply,mfderiv_subtype_val_apply]
      rfl
    · intro y _ v
      rw [hf,mfderiv_subtype_val_apply,mfderiv_subtype_val_apply]
      rfl
  exact {
    square := fun x v => h.square x.val v
    orthogonal := fun x v w => h.orthogonal x.val v w
    smooth := fun Y hY x => (hpar x Y (Eventually.of_forall hY)).1
    parallel := fun Y hY x => (hpar x Y (Eventually.of_forall hY)).2 }

omit [SigmaCompactSpace M] in
theorem open_bk (U : Opens M) (x : U) (h : BKAt G J x.val) :
    BKAt (G.restrictOpen U) (restrictComplex J U) x := by
  have he : paperRm (G.restrictOpen U) x = paperRm G x.val := by
    funext u v w z
    have hcurv := metricRm04StandardAt_restrictOpen G U x u v w z
    simp only [mfderiv_subtype_val_apply] at hcurv
    exact congrArg Neg.neg hcurv
  unfold BKAt
  rw [he]
  exact h

end Paper
end AncientKRF
end
