import FullKRF.FixedExtraction
import FullKRF.OverlapSequence

/-! # Simultaneous product coordinates on the two sides of the overlap -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


namespace Overlap.Sequence
variable {m : ℕ} (q : Sequence.{u} n m κ)

abbrev Left := Aligned q.src (fun i => (q.entry i).P.P)
abbrev Right := Aligned q.tgt (fun i => (q.entry i).Q.P)

theorem aligned : ∃ (σ : ℕ → ℕ) (h : StrictMono σ),
    Nonempty (q.subseq h).Left ∧ Nonempty (q.subseq h).Right := by
  obtain ⟨c⟩ := lemma_3_5_factorwise (Q := q.src) (D := fun i => (q.entry i).P.P)
    (fun i => (q.entry i).left)
  obtain ⟨d⟩ := lemma_3_5_factorwise (Q := q.tgt ∘ c.I.σ)
    (D := fun i => (q.entry (c.I.σ i)).Q.P) (fun i => (q.entry _).right)
  exact ⟨c.I.σ ∘ d.I.σ,c.I.strict.comp d.I.strict,
    ⟨c.align d.I.strict⟩,⟨d.align strictMono_id⟩⟩

theorem products :
    ∃ (σ : ℕ → ℕ) (h : StrictMono σ) (A : (q.subseq h).Left) (B : (q.subseq h).Right),
      A.asFactorwise.SmoothProduct ∧ B.asFactorwise.SmoothProduct := by
  obtain ⟨σ,h,⟨A⟩,⟨B⟩⟩ := q.aligned
  exact ⟨σ,h,A,B,A.asFactorwise.smooth_product,B.asFactorwise.smooth_product⟩

theorem select_matching (a r : ℝ)
    (hs : ∀ (σ : ℕ → ℕ) (h : StrictMono σ)
      (_A : (q.subseq h).Left) (_B : (q.subseq h).Right),
      ∃ i, ((q.subseq h).entry i).Matched a r) :
    ∃ i, (q.entry i).Matched a r := by
  obtain ⟨σ,h,⟨A⟩,⟨B⟩⟩ := q.aligned
  obtain ⟨i,hi⟩ := hs σ h A B
  exact ⟨σ i,hi⟩

end Overlap.Sequence

end Paper
end AncientKRF
end
