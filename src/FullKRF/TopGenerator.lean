import FullKRF.RealData
import DifferentialGeometry.Topology.Manifold.LinearModelChange
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldHomologyGenerator
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

/-! # Top homology of a simply connected compact factor in Theorem 2.15 -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
open DifferentialGeometry.Topology DifferentialGeometry.Manifold

omit [SigmaCompactSpace M]
variable [CompactSpace M] [SimplyConnectedSpace M]

/-- The top homology used at the end of Theorem 2.15. The model vector
space is lifted to the universe of M so that the integral generator theorem
applies without imposing a smallness condition on the manifold. -/
theorem top_generator :
    ∃ c : integralSingularHomology n M, Function.Bijective (fun k : ℤ => k • c) := by
  let E := EuclideanSpace ℝ (Fin n)
  let L : E ≃L[ℝ] ULift.{u} E := ContinuousLinearEquiv.ulift.symm
  let Z := LinearModelChange M L
  let : SimplyConnectedSpace Z := (inferInstance : SimplyConnectedSpace M)
  let : IsManifold (𝓡 n) 1 M := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : IsManifold 𝓘(ℝ,ULift.{u} E) 1 Z := LinearModelChange.isManifold L
  obtain ⟨c,hc,_⟩ := exists_integralSingularHomology_generator_of_simplyConnected
    (E := ULift.{u} E) (M := Z)
  have he : Module.finrank ℝ (ULift.{u} E) = n :=
    L.toLinearEquiv.finrank_eq.symm.trans finrank_euclideanSpace_fin
  have h : ∃ a : integralSingularHomology (Module.finrank ℝ (ULift.{u} E)) Z,
      Function.Bijective (fun k : ℤ => k • a) := ⟨c,hc⟩
  rw [he] at h
  exact h

theorem not_contractible_compact (hn : n ≠ 0) : ¬ ContractibleSpace M := by
  intro hc
  let : Subsingleton (integralSingularHomology n M) :=
    integralSingularHomology_subsingleton_of_contractible n hn M
  obtain ⟨c,hc',_⟩ := top_generator (M := M) (n := n)
  exact (zero_ne_one : (0:ℤ) ≠ 1) (hc' (Subsingleton.elim _ _))

end Paper
end AncientKRF
end
