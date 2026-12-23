import FullKRF.RealModuliLimit
import FullKRF.ParallelShrink
import FullKRF.ShrinkLiftComplex
import FullKRF.ShrinkStrict

/-! # A single symmetric slice suffices in the self-similar limit of Lemma 2.9(ii) -/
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

open Symmetry RealBackward
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open Isotropic.Deform

theorem LimitShrinker.moduli_iff [ConnectedSpace M] (h : LimitShrinker G κ) :
    InRealModuli G κ ↔ ParallelCurvature G := by
  constructor
  · intro hm
    obtain ⟨Q⟩ := hm.quotient
    exact Q.toSymmetricCover.parallel
  obtain ⟨f,hf⟩ := h.potential
  intro hp
  obtain ⟨Q,_⟩ := (hf.centered_iff_parallel h.pic).mpr hp
  exact h.moduli ⟨Q⟩

theorem LimitShrinker.moduli_of_strict [ConnectedSpace M] (h : LimitShrinker G κ)
    (hs : StrictPIC2 G) : InRealModuli G κ := by
  obtain ⟨_,hf⟩ := h.potential
  obtain ⟨Q,_⟩ := lemma_2_3_strict hf hs
  exact h.moduli ⟨Q⟩

theorem LimitShrinker.moduli_of_kahler [ConnectedSpace M] (h : LimitShrinker G κ)
    (hs : IsKahler G J) : InRealModuli G κ := by
  obtain ⟨_,hf⟩ := h.potential
  obtain ⟨Q,_⟩ := lemma_2_3_kahler hf h.pic hs
  exact h.moduli ⟨Q⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem moduliLimit_iff [NeZero n] [ConnectedSpace M] [T2Space (TangentBundle (𝓡 n) M)]
    {B : Train F κ} {c : Seed B} (hc : CompleteLimit c)
    (hs : let _ : ConnectedSpace (space c).M := c.targetConn
          SelfSimilarLimit (limit c) κ) :
    ModuliLimit c ↔ ParallelCurvature ((limit c).metric (-1)) := by
  let : ConnectedSpace (space c).M := c.targetConn
  change SelfSimilarLimit (limit c) κ at hs
  refine ⟨fun h => hs.reference.moduli_iff.mp h.2.2.1,fun h =>
    ⟨hc,hs,hs.reference.moduli_iff.mpr h,?_⟩⟩
  intro a ha
  obtain ⟨e,he⟩ := hs.isometric a ha
  apply (hs.slices a ha).moduli_iff.mpr
  rw [parallel_iff] at h ⊢
  intro x
  rw [← he,curvatureDerivativeNorm_pullbackMetricCross,h]

end Paper
end AncientKRF
end
