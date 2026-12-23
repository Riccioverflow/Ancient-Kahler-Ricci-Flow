import KRFSphere.Curved
import KRFSphere.Immersion
import KRFReduction.Cover
import DifferentialGeometry.Geometry.Metric.RicciSoliton.UniversalCover

/-! # Lift a nonflat shrinker and project a holomorphic isometric immersion -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Topology.Morse

namespace AncientKRF.Sphere
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

variable [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
  [ConnectedSpace M] [SecondCountableTopology M]

theorem Curved.lift (h : Curved g J) : Curved (liftedMetric g) (coverJ J) := by
  obtain ⟨f,hf⟩ := h.normalized
  refine ⟨h.kahler.universalCover,fun y => (h.bk (proj y)).universalCover,
    ⟨_,normalizedGradientRicciSoliton_liftedMetric hf⟩,?_,?_⟩
  · obtain ⟨D,hD⟩ := h.bounded
    exact ⟨D,fun y => (metricScalarAt_lifted g y).trans_le (hD _)⟩
  · let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    obtain ⟨x,hx⟩ := h.curved
    obtain ⟨y,rfl⟩ := DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected x
    exact ⟨y,hx.trans_eq (metricScalarAt_lifted g y).symm⟩

omit [FiniteDimensional ℝ E] [T2Space M] [CompleteSpace E] [SigmaCompactSpace M] [ConnectedSpace M] [SecondCountableTopology M] in
theorem projection_immersion (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (J : TangentJ 𝓘(ℝ,E) M) :
    HolomorphicImmersion (liftedMetric g) (coverJ J) g J proj := by
  refine ⟨proj_contMDiff,?_,coverJ_intertwines J⟩
  intro x v w
  rw [(proj_hasMFDerivAt_id (I := 𝓘(ℝ,E)) x).mfderiv]
  rfl

end AncientKRF.Sphere

namespace AncientKRF.Sphere
universe u
set_option maxHeartbeats 1600000
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.RicciSoliton

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {P : PointedRiemannianManifold.{u} (𝓡 n)}
  {B : TangentJ (𝓡 n) P.M} {V : ℕ → TangentJ (𝓡 n) P.M}
variable {u : C^∞⟮𝓡 n, P.M; ℝ⟯}

theorem Shrinker.toCurved (h : Shrinker P B u) : Curved P.metric B := by
  let : ConnectedSpace P.M := h.connected
  obtain ⟨_,hf⟩ := gradientRicciSoliton_exists_normalized h.complete h.soliton zero_lt_one
  rw [scaleMetric_one_eq] at hf
  obtain ⟨D,_,hD⟩ := h.bounded
  obtain ⟨x,hx,_⟩ := h.nonflat
  refine ⟨h.kahler,h.bk,⟨_,hf⟩,⟨(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)^2 * D,?_⟩,x,hx⟩
  intro y
  exact (scalar_le_norm P.metric y).trans (mul_le_mul_of_nonneg_left (hD y) (sq_nonneg _))

end AncientKRF.Sphere
end
