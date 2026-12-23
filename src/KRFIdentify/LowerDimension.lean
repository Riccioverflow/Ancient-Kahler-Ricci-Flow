import KRFIdentify.ExactLimit
import KRFSphere.LargeLimit

/-! # Dimension bound on a nonflat factor admitting a fixed exact positive form -/
noncomputable section
open Bundle Manifold Set Filter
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
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

namespace MarkedLimit

open Sphere Backward
open DifferentialGeometry.Topology.Morse
set_option backward.isDefEq.respectTransparency false
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact
variable (c : MarkedLimit F o ht) {B : TangentJ (𝓡 n) c.P.M} {D : ℝ}


theorem slice_of_exact [ConnectedSpace M] {u : C^∞⟮𝓡 n, c.P.M; ℝ⟯}
    (hs : Shrinker c.P B u) (hc : Parallel.SmoothCharts (c.pulledJ J) B)
    (hk : IsKahler (F.S.metric 0) J) {q : SmoothRiemannianMetric (𝓡 n) M}
    (hq : ExactForm q J) : ∃ d : ℕ, 4 ≤ d ∧ d + 2 ≤ n ∧
      ∃ (C : PositiveFactor.{u} d) (f : C.N → c.P.M),
        HolomorphicImmersion C.metric C.complex c.P.metric B f ∧
        ∀ x v, ricciTensor c.P.metric (f x) (mfderiv 𝓘(ℝ,MorseModel d) (𝓡 n) f x v)
          (mfderiv 𝓘(ℝ,MorseModel d) (𝓡 n) f x v) = ricciTensor C.metric x v v := by
  let : ConnectedSpace c.P.M := hs.connected
  have hn : ¬CompactSpace c.P.M := by
    intro H
    obtain ⟨i,hi⟩ := (c.source (K := univ) isCompact_univ).exists
    obtain ⟨e,_⟩ := onto_compact (c.D i) hi
    let : CompactSpace M := e.surjective.compactSpace e.contMDiff.continuous
    let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by have := hs.toCurved.two; omega⟩
    obtain ⟨α,hα⟩ := hq
    apply no_exact_taming hk α
    intro y v hv
    rw [hα]
    apply q.pos
    intro hz
    have h₁ := hk.square y v
    rw [hz,map_zero,eq_neg_iff_add_eq_zero,zero_add] at h₁
    exact hv h₁
  have hl : Dolbeault.Compared (c.pulledJ J) J c.D := by
    intro K hK
    exact (c.source hK).mono fun _ h => ⟨h,fun _ hx => c.intertwines (h hx)⟩
  have he : Dolbeault.Exact q J := hq
  simpa only [finrank_euclideanSpace_fin] using hs.toCurved.positive_slice hn he hk.square hc hl

theorem directions_of_exact [ConnectedSpace M] {u : C^∞⟮𝓡 n, c.P.M; ℝ⟯}
    (hs : Shrinker c.P B u) (hc : Parallel.SmoothCharts (c.pulledJ J) B)
    (hk : IsKahler (F.S.metric 0) J) {q : SmoothRiemannianMetric (𝓡 n) M}
    (hq : ExactForm q J) : ∃ d : ℕ, 4 ≤ d ∧ d + 2 ≤ n ∧
      ∃ (x : c.P.M) (A : MorseModel d →ₗ[ℝ] c.V x),
        ∀ v, v ≠ 0 → 0 < ricciTensor c.P.metric x (A v) (A v) := by
  obtain ⟨d,h₄,hd,C,i,_,hr⟩ := c.slice_of_exact hs hc hk hq
  let x := Classical.arbitrary C.N
  refine ⟨d,h₄,hd,i x,(mfderiv 𝓘(ℝ,MorseModel d) (𝓡 n) i x).toLinearMap,?_⟩
  exact fun v hv => (C.positive x v hv).trans_eq (hr x v).symm

theorem large_of_exact [ConnectedSpace M] {u : C^∞⟮𝓡 n, c.P.M; ℝ⟯}
    (hs : Shrinker c.P B u) (hc : Parallel.SmoothCharts (c.pulledJ J) B)
    (hk : IsKahler (F.S.metric 0) J) {q : SmoothRiemannianMetric (𝓡 n) M}
    (hq : ExactForm q J) : 6 ≤ n := by
  obtain ⟨_,hd,hk',_⟩ := c.directions_of_exact hs hc hk hq
  omega

end MarkedLimit
end AncientKRF.Factor
end
