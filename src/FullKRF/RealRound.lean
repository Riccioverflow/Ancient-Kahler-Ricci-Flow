import FullKRF.RealRadial
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
import DifferentialGeometry.Topology.Sphere.SphereSimplyConnected
import DifferentialGeometry.Topology.Manifold.ULift
import DifferentialGeometry.Geometry.Curvature.RicciPullback

/-! # Round shrinking spheres as compact symmetric Einstein factors -/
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
open DifferentialGeometry.Topology
attribute [local instance] uliftChartedSpace isManifold_ulift
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

abbrev UnitSphere (k : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1)

local instance roundRank (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+1))) = k+1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem round_factor {k : ℕ} (hk : 2 ≤ k) :
    ∃ N : RealFactor.{u} k, ∃ e : N.X ≃ₘ⟮𝓡 k,𝓡 k⟯ UnitSphere k,
      pullbackMetricCross
        (roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin (k+1))) hk) e = N.g := by
  let : NeZero k := ⟨by omega⟩
  let : CompactSpace (UnitSphere k) := Metric.sphere.compactSpace 0 1
  let e : ULift.{u} (UnitSphere k) ≃ₘ⟮𝓡 k,𝓡 k⟯ UnitSphere k :=
    (uliftDiffeomorph (𝓡 k) (UnitSphere k)).symm
  let : SimplyConnectedSpace (ULift.{u} (UnitSphere k)) :=
    e.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr
      (simplyConnectedSpace_sphere_of_two_le hk)
  let : CompactSpace (ULift.{u} (UnitSphere k)) := e.symm.toHomeomorph.compactSpace
  let g := roundSphereShrinkerMetric (A := EuclideanSpace ℝ (Fin (k+1))) hk
  let g' := pullbackMetricCross g e
  have hEin : ∀ x (v w : TangentSpace (𝓡 k) x),
      ricciTensor g' x v w = 1/2 * g'.inner x v w := by
    intro x v w
    unfold g'
    rw [ricciTensor_pullbackMetricCross,pullbackMetricCross_inner]
    exact roundSphereShrinkerMetric_ricciTensor hk _ _ _
  have hsym : GlobalSymmetry g' := by
    apply symmetry_of_radial (RiemannianMetricComplete.pullbackCross g e
      (roundSphereShrinkerMetric_complete (A := EuclideanSpace ℝ (Fin (k+1))) hk))
    apply parallel_radial_of_space_form (c := (roundSphereShrinkerRadius k ^ 2)⁻¹)
    intro x v w z
    apply (e.mfderivToContinuousLinearEquiv (by simp) x).injective
    have de (v : TangentSpace (𝓡 k) x) :
        (e.mfderivToContinuousLinearEquiv (by simp) x) v = mfderiv (𝓡 k) (𝓡 k) e x v :=
      congrArg (fun T : TangentSpace (𝓡 k) x →L[ℝ] TangentSpace (𝓡 k) (e x) => T v)
        (e.mfderivToContinuousLinearEquiv_coe (by decide))
    rw [de,de]
    rw [riemannOp_pullbackMetricCross,map_smul,map_sub,map_smul,map_smul,
      pullbackMetricCross_inner,pullbackMetricCross_inner]
    unfold g roundSphereShrinkerMetric
    rw [riemannOp_scaleMetric,round_riemann_one,scaleMetric_inner,scaleMetric_inner,
      smul_sub,smul_smul,smul_smul,inv_mul_cancel_left₀ (sq_pos_of_pos
        (roundSphereShrinkerRadius_pos hk)).ne',inv_mul_cancel_left₀ (sq_pos_of_pos
        (roundSphereShrinkerRadius_pos hk)).ne']
  exact ⟨{ X := ULift.{u} (UnitSphere k), g := g', symm := hsym, einstein := hEin },e,rfl⟩

end Paper
end AncientKRF
end
