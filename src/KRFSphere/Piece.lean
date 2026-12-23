import KRFSphere.Core
import KRFSphere.Lift

/-! # A positive-dimensional compact Kähler shrinker maps into the original noncompact limit -/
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

open Product DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply
attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact

theorem Curved.simply_connected_piece [SimplyConnectedSpace M] (hs : Curved g J)
    (hn : ¬CompactSpace M) :
    ∃ (d k : ℕ) (C : PositiveFactor.{u} d) (i : C.N → M), 0 < k ∧
      Module.finrank ℝ E = d + 2*k ∧ Function.Injective i ∧
      HolomorphicImmersion C.metric C.complex g J i := by
  rcases hs.alternative with ⟨hc,_⟩ | ⟨m,hm,⟨S⟩⟩
  · exact (hn hc).elim
  obtain ⟨d,k,C,i,hd,hi,hι⟩ := positive_factor m (hs.remove S)
  have he : Function.Injective (planeSlice S) := by
    intro x y hxy
    exact congrArg (fun p : (S.N × ℝ) × ℝ => p.1.1) (S.F.injective hxy)
  exact ⟨d,k+1,C,planeSlice S ∘ i,by omega,by omega,he.comp hi,
    (plane_inclusion S hs.kahler).comp hι⟩

/-- Projection preserves the metric and complex differential. The projected
map is an immersion, with no assertion of global injectivity. -/
theorem Curved.piece [ConnectedSpace M] (hs : Curved g J) (hn : ¬CompactSpace M) :
    ∃ (d k : ℕ) (C : PositiveFactor.{u} d) (i : C.N → M), 0 < k ∧
      Module.finrank ℝ E = d + 2*k ∧ HolomorphicImmersion C.metric C.complex g J i := by
  let : Inhabited M := ⟨Classical.arbitrary M⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := 𝓘(ℝ,E))
  let : SecondCountableTopology M := Comparison.Volume.secondCountableTopology_of_sigmaCompact 𝓘(ℝ,E)
  have hu : ¬CompactSpace (UniversalCover M) := by
    intro hc
    let : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    have hp : Function.Surjective (proj : UniversalCover M → M) :=
      DifferentialGeometry.Topology.universalCover_proj_surjective_of_pathConnected
    exact hn (hp.compactSpace (proj_contMDiff (I := 𝓘(ℝ,E))).continuous)
  obtain ⟨d,k,C,i,hk,he,_,hi⟩ := hs.lift.simply_connected_piece hu
  exact ⟨d,k,C,proj ∘ i,hk,he,(projection_immersion g J).comp hi⟩

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {P : PointedRiemannianManifold.{u} (𝓡 n)}
  {B : TangentJ (𝓡 n) P.M} {u : C^∞⟮𝓡 n, P.M; ℝ⟯}

theorem Shrinker.compact_piece (h : Shrinker P B u) (hn : ¬CompactSpace P.M) :
    ∃ (d k : ℕ) (C : PositiveFactor.{u} d) (i : C.N → P.M),
      2 ≤ d ∧ Even d ∧ 0 < k ∧ n = d + 2*k ∧
      HolomorphicImmersion C.metric C.complex P.metric B i ∧
      ∀ x, Function.Injective (mfderiv 𝓘(ℝ,MorseModel d) (𝓡 n) i x) := by
  let : ConnectedSpace P.M := h.connected
  obtain ⟨d,k,C,i,hk,hd,hi⟩ := h.toCurved.piece hn
  rw [finrank_euclideanSpace_fin] at hd
  exact ⟨d,k,C,i,C.dimension.1,C.dimension.2,hk,hd,hi,hi.injective_derivative⟩

end AncientKRF.Sphere
end
