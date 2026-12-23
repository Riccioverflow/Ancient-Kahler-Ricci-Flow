import KRFRank.PositiveShrinkLimit
import KRFRank.SolitonCubic
import KRFRank.SolitonExtrema
import KRFRank.WeightAction

/-! # The first moment of the marked limit detects classification in real dimension four -/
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

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
open EntropyRigidity DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.Intrinsic DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp
local notation "volP" => riemannianVolumeMeasure (𝓡 n) P.M P.metric

theorem Blowdown.classification_of_moment_four (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop)
    (hm : (∫ x, f x - 2 ∂volP) ≤ 0) : Classification F J := by
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  let : ConnectedSpace P.M := hc.shrinker.connected
  apply hc.classification_of_constant_potential_four h hd hu
  apply Soliton.constant_of_moment hc.shrinker.soliton hc.normalized
  rw [finrank_euclideanSpace_fin, show (n : ℝ) / 2 = 2 by rw [hd]; norm_num]
  exact hm

theorem Blowdown.classification_iff_moment_four (hc : Blowdown F J κ p ht P B f V)
    (h : F.KappaSolution J κ) (hd : n = 4) (hu : Tendsto T atTop atTop) :
    Classification F J ↔ (∫ x, f x - 2 ∂volP) ≤ 0 := by
  refine ⟨fun hf => ?_,hc.classification_of_moment_four h hd hu⟩
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  let : ConnectedSpace P.M := hc.shrinker.connected
  have he := (hc.classification_iff_potential_four h hd hu).mp hf
  have hm := Soliton.first_moment hc.shrinker.soliton hc.normalized
  rw [finrank_euclideanSpace_fin, show (n : ℝ) / 2 = 2 by rw [hd]; norm_num] at hm
  rw [hm]
  have h₀ : ∀ x, gradFun P.metric f x = 0 := fun x =>
    gradientFun_eq_zero_of_isLocalMin P.metric
      (show IsLocalMin (f : P.M → ℝ) x from Eventually.of_forall fun y => (he x y).le)
      (f.contMDiff.mdifferentiable (by simp) x)
  have hz : ∀ x, gradSq P.metric f x = 0 := by
    intro x
    change P.metric.inner x (gradFun P.metric f x) (gradFun P.metric f x) = 0
    rw [h₀]
    simp
  simp_rw [hz]
  simp

end Backward
end AncientKRF
end
