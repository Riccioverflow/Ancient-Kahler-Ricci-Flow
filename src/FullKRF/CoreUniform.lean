import FullKRF.CoreTransport
import FullKRF.CoreBalls

/-! # Uniform deformation on all late rescaled slices -/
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

variable [ConnectedSpace M]

/-- A single radius works at all sufficiently late indices. If this
failed, a sequence requiring unbounded radii would have a subsequential limit,
whose compactly supported deformation gives a contradiction. -/
theorem eventually_move (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (p : M) (hr : 0 < R) (Z : Type u) [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ i in atTop,
      Shrinks Z (windowBall F p R i) (windowBall F p (2*width hi+1) i)
        (windowBall F p D i) := by
  simp only [eventually_atTop]
  by_contra! hno
  choose k hk hfail using fun i : ℕ => hno ((i:ℝ)+1) (by positivity) i
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  obtain ⟨c,⟨C⟩⟩ := core_seed h hi hn p (fun i => clock_pos (k i)) (clock_large.comp hk')
  obtain ⟨D,_,hm⟩ := move_on_sequence c (p := p) (fun _ => rfl) (width_nonneg hi) C hr Z
  have hD : ∀ᶠ i in atTop, D ≤ (index c i : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (increasing c).tendsto_atTop).eventually
      (eventually_ge_atTop D)
  obtain ⟨i,hm',hd⟩ := (hm.and hD).exists
  apply hfail (index c i)
  exact hm'.mono (by exact subset_rfl) (by exact subset_rfl)
    (ball_mono (i := k (index c i)) (by linarith : D ≤ (index c i:ℝ)+1))

end Soul

end Paper
end AncientKRF
end
