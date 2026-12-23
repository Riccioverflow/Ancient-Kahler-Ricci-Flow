import FullKRF.FixedTypes

/-! # A common subsequence with every pointed normalized factor fixed on both sides of an overlap -/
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

theorem rigid_pair :
    ∃ (σ : ℕ → ℕ) (h : StrictMono σ) (A : (q.subseq h).Left) (B : (q.subseq h).Right),
      A.Fixed ∧ B.Fixed := by
  obtain ⟨σ,h,⟨A⟩,⟨B⟩⟩ := q.aligned
  obtain ⟨τ,k,ha⟩ := A.fix_types
  obtain ⟨ρ,l,hb⟩ := (B.sub k).fix_types
  exact ⟨σ ∘ τ ∘ ρ,h.comp (k.comp l),(A.sub k).sub l,(B.sub k).sub l,ha.subseq l,hb⟩

theorem select_rigid (a r : ℝ)
    (hs : ∀ (σ : ℕ → ℕ) (h : StrictMono σ)
      (A : (q.subseq h).Left) (B : (q.subseq h).Right), A.Fixed → B.Fixed →
      ∃ i, ((q.subseq h).entry i).Matched a r) :
    ∃ i, (q.entry i).Matched a r := by
  obtain ⟨σ,h,A,B,hA,hB⟩ := q.rigid_pair
  obtain ⟨i,hi⟩ := hs σ h A B hA hB
  exact ⟨σ i,hi⟩

end Overlap.Sequence

end Paper
end AncientKRF
end
