import FullKRF.LimitCore
import FullKRF.RealShrink
import FullKRF.RealLimitTopology

/-! # A bounded essential slice in every nonflat Type-I limit -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Paper
open RealBackward
namespace Soul
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle


open Set
variable {p : M} {W R : ℝ}

/-- The same width works for every pointed limit of this flow. -/
def width (hi : F.IsTypeI) : ℝ :=
  shrinkWidth n ((n:ℝ)^2 * (AncientFlow.dilate_typeI hi).choose)

omit [NeZero n] [T2Space (TangentBundle (𝓡 n) M)] in
theorem width_nonneg (hi : F.IsTypeI) : 0 ≤ width hi := shrinkWidth_nonneg _ _

theorem core_of_seed (c : Seed B) (hp : ∀ i, B.p i = p) (hn : Nonflat F) :
    Nonempty (Core (space c).metric (space c).basepoint (shrinkWidth n ((n:ℝ)^2 * B.C))) := by
  let : ConnectedSpace M := c.sourceConn
  let : ConnectedSpace (space c).M := c.targetConn
  obtain ⟨f,hf⟩ := anchor_shrinker c p hp hn.two_le
  have hpic : ∀ x, PIC2 (paperRm (space c).metric x) := by
    rw [← RealBackward.initial c]
    exact RealBackward.pic c 0 zero_lt_one
  obtain ⟨P⟩ := hf.cover_splitting hpic
  obtain ⟨t,ht,x,hx⟩ := hn
  obtain ⟨_,_,hs⟩ := all_times c p hp ht hx
  refine exists_core P _ ?_ ?_
  · have h := (hs (-1) (by norm_num)).2
    change ∀ x, 0 < metricScalarAt (RealBackward.metric c (-1+1)) x at h
    rwa [neg_add_cancel,RealBackward.initial] at h
  · intro z
    have h := (scalar_bounds c 0 zero_lt_one z).2
    change metricScalarAt (RealBackward.metric c 0) z ≤ (n:ℝ)^2 * (B.C/(1-0)) at h
    rwa [RealBackward.initial,sub_zero,div_one] at h

theorem core_seed (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F) [ConnectedSpace M]
    (p : M) {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ c : Seed (train h hi ht hu (fun _ => p)),
      Nonempty (Core (space c).metric (space c).basepoint (width hi)) := by
  obtain ⟨c⟩ := seed_exists (train h hi ht hu (fun _ => p))
  exact ⟨c,core_of_seed c (p := p) (fun _ => rfl) hn⟩

end Soul

end Paper
end AncientKRF
end
