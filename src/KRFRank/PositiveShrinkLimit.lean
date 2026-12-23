import KRFRank.InteriorLimit
import KRFRank.Oscillation
import KRFRank.RankFourPositive

/-! # A nonconstant potential on a positively curved compact shrinker in case of failure -/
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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
set_option backward.isDefEq.respectTransparency false

variable [CompactSpace M] {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}
  {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {f : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}

open TwoPlanes

theorem positive_shrinker_of_failure_four (h : F.KappaSolution J κ) (hd : n = 4)
    (hf : ¬ Classification F J) (p : M) (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ (P : PointedRiemannianManifold.{u} (𝓡 n)) (B : TangentJ (𝓡 n) P.M)
      (f : C^∞⟮𝓡 n, P.M; ℝ⟯) (V : ℕ → TangentJ (𝓡 n) P.M),
      Blowdown F J κ p ht P B f V ∧ CompactSpace P.M ∧ SimplyConnectedSpace P.M ∧
      (∃ G : AncientFlow (𝓡 n) P.M, G.S.metric (-(1/2)) = P.metric ∧
        G.KappaSolution B κ ∧ ¬ Classification G B) ∧
      (∀ x, ∀ v w : TangentSpace (𝓡 n) x, P.metric.inner x v v = 1 →
        P.metric.inner x w w = 1 → P.metric.inner x v w = 0 →
        0 < paperRm P.metric x v w v w) ∧
      (∀ x v, v ≠ 0 → 0 < ricciTensor P.metric x v v) ∧
      (∃ x y, f x ≠ f y) ∧ (∃ x y, metricScalarAt P.metric x ≠ metricScalarAt P.metric y) := by
  rcases flat_or_marked_blowdown h p ht hu with he | ⟨hn,htan,c,f,V,hc⟩
  · exact (hf (Or.inl he)).elim
  let : CompactSpace (space c).M := hc.compact.mpr inferInstance
  let : ConnectedSpace (space c).M := hc.shrinker.connected
  obtain ⟨G,he,hG⟩ := marked_interior c
  have hq : ¬ ∀ x y, f x = f y := mt (hc.classification_iff_potential_four h hd hu).mpr hf
  have hr := mt (hc.classification_iff_scalar_four h hd hu).mpr hf
  have ht' : -(1/2:ℝ) < 0 := by norm_num
  have hg : ¬ Classification G (complex c) := by
    intro hg
    apply hr
    intro x y
    rw [← he]
    exact hg.scalar_constant ht'.le x y
  have hs := (hG.positive_of_failure_four hd hg).2 _ ht'
  have hp := hG.compact_ricci_positive _ ht'.le
  rw [he] at hs hp
  push Not at hr hq
  exact ⟨space c,complex c,f,V,hc,inferInstance,hG.simply_of_compact,
    ⟨G,he,hG,hg⟩,hs,hp,hq,hr⟩

end Backward
end AncientKRF
end
