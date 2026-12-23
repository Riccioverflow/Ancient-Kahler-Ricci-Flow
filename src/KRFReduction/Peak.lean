import KRFReduction.Lift

/-!
# A simply connected noncompact normalized eternal solution

The metric and complex structure are the actual lifts. The hypotheses
of the original ancient solution are unchanged. Positive Ricci curvature
on this cover is not assumed.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Volume
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Analysis.TimeInterval
namespace AncientKRF
set_option maxHeartbeats 1400000

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]

structure PeakFlow (I : ModelWithCorners ℝ E H) (κ : ℝ) where
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace H M]
  [smooth : IsManifold I ∞ M]
  [t2 : T2Space M]
  [sigmaCompact : SigmaCompactSpace M]
  [simply : SimplyConnectedSpace M]
  noncompact : ¬ CompactSpace M
  p : M
  S : SolutionFamily (I := I) (M := M)
  J : TangentJ I M
  solution : EternalKappaSolution S J κ
  peak : ScalarPeak S p

section
variable [NeZero (Module.finrank ℝ E)] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {S : SolutionFamily (I := I) (M := M)} {J : TangentJ I M} {κ : ℝ}

theorem EternalKappaSolution.peak_cover (h : EternalKappaSolution S J κ)
    {p : M} (hp : ScalarPeak S p) : Nonempty (PeakFlow.{u} I κ) := by
  let _ : Inhabited M := ⟨p⟩
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let _ : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let _ : SecondCountableTopology M := secondCountableTopology_of_sigmaCompact I
  let q : UniversalCover M := basePoint
  have hq : ScalarPeak S.universalCover q := ScalarPeak.universalCover (q := q) hp
  have hs := h.universalCover
  exact ⟨{
    M := UniversalCover M
    noncompact := hs.noncompact hq
    p := q
    S := S.universalCover
    J := coverJ J
    solution := hs
    peak := hq }⟩

end

open Eternal
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

theorem AncientFlow.KappaSolution.peak_cover [ConnectedSpace M]
    (h : F.KappaSolution J κ) (fail : ¬ F.IsTypeI) :
    Nonempty (PeakFlow.{u} (𝓡 n) κ) := by
  obtain ⟨B,c,_,_,_,_,_,hr,_,hk,hp,_⟩ := h.eternal_kahler_limit fail
  let _ := hr.connected
  exact hk.peak_cover hp

end AncientKRF
