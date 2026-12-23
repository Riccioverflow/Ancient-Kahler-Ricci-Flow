import FullKRF.RealMass
import KRFIdentify.Comparison
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.QuadraticBounds

/-! # Identifying a slice with an independently normalized blow-down -/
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
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

variable {τ : ℝ} {σ : ℕ → ℕ}


open Identify
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

theorem ratio_charts (c : Seed B) (hτ : 0 < τ) (hσ : StrictMono σ)
    (p : M) (hp : ∀ i, B.p i = p) :
    Charts (ratioPoint c hτ).metric (space c).basepoint
      (fun i => Reduced.slice F 0 (mul_pos (B.pos (index c (σ i))) hτ))
      p (fun i => (maps c).partialDiffeomorph (diag c (σ i))) := by
  let Φ := ratioMaps c hτ hσ
  obtain ⟨C,hC⟩ := ratio_convergence c hτ hσ
  refine ⟨fun i => ((maps c).basepoint_map _).trans (hp _),?_⟩
  intro K hK L hL
  have he : 0 < L-1 := sub_pos.mpr hL
  have hh := C.converges K hK 0
  rw [show C.domain = CanonicalMetricCompactness.canonicalSourceData Φ from funext hC] at hh
  have hq := pointed_metric_eventually_quadratic_bounds (Phi := Φ) hK hh
    (show 0 < (L-1)/(1+(L-1)) by positivity)
  filter_upwards [hq] with i hi
  refine ⟨hi.1,fun x hx v => ?_⟩
  have hv := hi.2 x hx v
  have ha := quadratic_comparison_of_relative_error
    (metric_inner_self_nonneg (ratioPoint c hτ).metric x v)
    (metric_inner_self_nonneg ((ratioSeq c hτ).obj (σ i)).metric (Φ.map i x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ.map i) x v)) he
    (abs_le.mpr ⟨by linarith only [hv.1],by linarith only [hv.2]⟩)
  rw [show 1+(L-1) = L by ring] at ha
  exact ha

end RealBackward
end AncientKRF
end
