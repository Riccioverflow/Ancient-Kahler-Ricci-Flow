import KRFIdentify.Charts
import KRFShrinker.Result

/-! # Quadratic control of the total-space limit at the shrinker time -/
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
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}
  {B : Train F J κ}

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

open Identify

theorem anchor_charts (h : F.KappaSolution J κ) (p : M) {T : ℕ → ℝ}
    (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop)
    (c : Seed (train h ht hu (fun _ => p))) :
    ∃ (τ : ℕ → ℕ) (D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞),
      StrictMono τ ∧ Charts (space c).metric (space c).basepoint
        (fun i => (F.dilate (ht (τ i))).metric 0) p D := by
  let B := train h ht hu (fun _ => p)
  let C := B.reindex (increasing c)
  let d : CanonicalMetricCompactness (C.pointed zero_lt_one).atZero :=
    Initial.reindex c.toCanonicalMetricCompactness (diag_mono c)
  have ht0 : (0:ℝ) ∈ Set.Ioo (-1) 1 := ⟨by norm_num,zero_lt_one⟩
  have hh := Fields.marked_of_canonical (X := C.pointed zero_lt_one) d
    ht0 rfl (C.complete zero_lt_one) (C.bounded zero_lt_one)
  obtain ⟨φ,hφ,g,_,hg,_,_,_,_,hctl,_⟩ := hh
  let D : ℕ → PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
    fun i => (maps c).partialDiffeomorph (diag c (φ i))
  refine ⟨index c ∘ φ,D,(increasing c).comp hφ,charts_of_close
    (fun i => centered c (φ i)) ?_⟩
  intro K hK ε hε
  change g 0 = (space c).metric at hg
  rw [← hg]
  exact hctl 0 ht0 K hK ε hε

end Backward
end AncientKRF
end
