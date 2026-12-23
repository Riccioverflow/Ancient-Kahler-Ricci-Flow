import KRFRank.SharpComparison
import KRFRank.Blowdown
import KRFRank.ScaledRicci

/-! # Transfer of a lower Ricci bound from one compact blowdown -/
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

theorem Blowdown.approximate_lower (hc : Blowdown F J κ p ht P B f V)
    (hu : Tendsto T atTop atTop) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hr : ∀ x w, b * P.metric.inner x w w ≤ ricciTensor P.metric x w w) :
    ∃ᶠ s in atTop, ∀ y, ScaledLower F y s a := by
  let : CompactSpace P.M := hc.compact.mpr inferInstance
  let : Nonempty P.M := ⟨P.basepoint⟩
  obtain ⟨σ,G,D,hσ,hG,_,hd⟩ := hc.comparisons
  have hl := lower_approximation hG isCompact_univ ha hab (fun x _ => hr x)
  apply (hu.comp hσ.tendsto_atTop).frequently
  apply Eventually.frequently
  filter_upwards [hl,(hd univ isCompact_univ).2] with i hi he
  obtain ⟨e,he'⟩ := onto_compact (D i) he.1
  let g := (F.dilate (ht (σ i))).metric 0
  have hg : pullbackMetricCross g e = G i := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [pullbackMetricCross_inner,he']
    exact ((he.2 x (mem_univ x)).2 v w).symm
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  apply (scaled_iff (ht (σ i))).mpr
  intro w
  obtain ⟨v,rfl⟩ := (e.mfderivToContinuousLinearEquiv (by decide) x).surjective w
  have hric := ricciTensor_pullbackCross g e x v v
  have hinner := pullbackMetricCross_inner g e x v v
  rw [hg] at hric hinner
  have h := hi x (mem_univ x) v
  rw [hric,hinner] at h
  exact h

end Backward
end AncientKRF
end
