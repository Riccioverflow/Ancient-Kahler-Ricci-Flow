import FullKRF.PointedMixedBounds

/-! # Uniform mixed estimates on growing Ricci flow windows -/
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

variable {n : ℕ} {κ : ℝ}

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Metric.Convergence
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}


open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields
open DifferentialGeometry.RicciFlow.Compactness.Fields

namespace WindowExtraction
variable (c : WindowExtraction B) [NeZero n]

/-- Discard a finite prefix so that all the rescaled solutions exist
on the larger interval [-R-1,0]. Undo the index shift after using
the closed-window result, keeping the very same comparison maps. -/
theorem mixed_time {R : ℝ} (hR : 0 < R) :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) c.P.M, c.Pulls G ∧
      ∀ K : Set c.P.M, IsCompact K → ∀ p : ℕ, ∀ δ : ℝ, 0 < δ →
        ∀ᶠ i in atTop, MixedMetricBound (G i) c.S.metric K R δ p := by
  obtain ⟨k,hk⟩ := exists_nat_gt R
  let a := -R - 1
  have ha : a < -R := by unfold a; linarith
  have ha' := ha.trans (neg_neg_of_pos hR)
  have hslab (i : ℕ) : -((c.index (i+k):ℝ)+2) ≤ a := by
    have hi : (k:ℝ) ≤ c.index (i+k) :=
      Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (c.increasing.id_le (i+k)))
    unfold a
    linarith
  let X : PointedFlowSeq.{u} (𝓡 n) :=
    ⟨RealTimeInterval.closed a 0 ha'.le,
      fun i => { M := B.M (c.index (i+k)), basepoint := B.point (c.index (i+k)),
                 S := B.S (c.index (i+k)), isSolution := B.solves _ a (hslab i) ha' }⟩
  have hshift : StrictMono (fun i : ℕ => i+k) := fun _ _ h => Nat.add_lt_add_right h k
  let Φ : PointedCGHMaps X c.P id :=
    ⟨fun i => c.chart (i+k),
      c.maps.source_exhausts.comp_subseq (c.strict.comp hshift),
      fun i => c.maps.base_mem (c.ψ (i+k)),fun i => c.center (i+k)⟩
  have hsrc : SourceIsSigmaCompact Φ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) (Φ.source_open i)
  have htgt : TargetIsSigmaCompact Φ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 n) (Φ.target_open i)
  obtain ⟨bf⟩ := nonempty_bumpFamily Φ
  let G := gSeqExt Φ c.P.metric bf hsrc
  let H := fun i => G (i-k)
  have hG (K : Set c.P.M) (hK : IsCompact K) :
      ∀ᶠ i in atTop, ∃ U : Set c.P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (c.chart (i+k)).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w, (G i t).inner x v w = c.pulled t (i+k) x v w :=
    eventually_gSeqExt_eq_pullback Φ c.P.metric bf hsrc K hK
  have hH : c.Pulls H := by
    intro K hK
    filter_upwards [(tendsto_sub_atTop_nat k).eventually (hG K hK),eventually_ge_atTop k]
      with i hi hik
    rw [Nat.sub_add_cancel hik] at hi
    exact hi
  refine ⟨H,hH,?_⟩
  intro K hK p δ hδ
  have hconv (Q : Set c.P.M) (hQ : IsCompact Q) (r : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ N : ℕ, ∀ i ≥ N, ∀ t ∈ Icc (-R) 0,
        metricDerivNormSupOn Q r (G i t) (c.S.metric t) c.P.metric < η := by
    apply eventually_atTop.mp
    filter_upwards [(tendsto_add_atTop_nat k).eventually
      (c.compact_time hH (-R) Q hQ r η hη)] with i hi
    simpa only [H,Nat.add_sub_cancel] using hi
  exact (tendsto_sub_atTop_nat k).eventually
    (pointed_mixed_bounds Φ bf hsrc htgt c.S c.solves ha hR
      (fun _ h => h) (fun _ h => h) hconv K hK p hδ)

end WindowExtraction

end Paper
end AncientKRF
end
